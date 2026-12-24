import Collatz.Community.Ledger.HalfRise
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An exact one-counter test for failure of all half-integral openings

Use the true HLPhaseBudget.Row, cost bound B, and U = the minimum phase score.
The simple forward test counter_test only needs one initial visitor and the
height zero marks. The simultaneous version unit_test uses a minimum integer
threshold over all unit visitors. World.cut bounds the height needed to attain
it. The resulting alphabet has twenty symbols independently of B. This does
not assert that the input can be computed from the initial integer or that
every escape is impossible.
-/

namespace CollatzConjecture.HalfRise

variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}

/-- A positive excess over U would grow at least linearly relative to F,
contradicting the bounded additive margin. -/
theorem World.below_of_margin (w : World P S E d K U F B) (Q : ℕ → ℝ)
    (growth : ∀ i, 3*Q i ≤ 2^d i*Q (i+1)) (margin : ∀ i, Q i ≤ U i + B) :
    ∀ i, Q i ≤ U i := by
  intro i
  by_contra! h
  have fp : 0 < F i := lt_of_lt_of_le zero_lt_one (w.flo i)
  have bp := fp.trans_le (w.fhi i)
  let ε := (Q i - U i) / F i
  have ep : 0 < ε := div_pos (sub_pos.mpr h) fp
  let c := ε / (3*B)
  have cp : 0 < c := div_pos ep (by positivity)
  have ce : c * (3*B) = ε := div_mul_cancel₀ _ (by positivity)
  have lower (m : ℕ) : (ε + (m:ℝ)*c) * F (i+m) ≤ Q (i+m) - U (i+m) := by
    induction m with
    | zero =>
      rw [Nat.add_zero, Nat.cast_zero, zero_mul, add_zero]
      exact (div_mul_cancel₀ _ fp.ne').le
    | succ m ih =>
      have hs := w.fr (i+m)
      have hf : (2:ℝ)^d (i+m)*F (i+m+1) ≤ 3*B := by
        linarith only [hs, w.fhi (i+m)]
      have cost : c * ((2:ℝ)^d (i+m)*F (i+m+1)) ≤ ε :=
        (mul_le_mul_of_nonneg_left hf cp.le).trans_eq ce
      have hm : 0 ≤ (m:ℝ)*c := by positivity
      rw [Nat.cast_succ, ← Nat.add_assoc i m 1]
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^d (i+m) by positivity)
      linarith only [growth (i+m), w.rate (i+m), ih, hm, cost,
        congrArg (fun t => (ε + (m:ℝ)*c)*t) hs]
  obtain ⟨m, hm⟩ := exists_nat_gt (B / c)
  have ht := (div_lt_iff₀ cp).mp hm
  have hp : 0 < ε + (m:ℝ)*c := by positivity
  have hh := le_mul_of_one_le_right hp.le (w.flo (i+m))
  linarith only [ep, ht, hh, lower m, margin (i+m)]

/-- Keep a strict error of less than one integer step above the lower
barrier. The strict integral transition saves a full unit before division. -/
theorem World.low_safe (w : World P S E d K U F B) (E' : ℕ → ℤ)
    (near : ∀ i, (2:ℤ)^d i*E' (i+1) < 3*E' i+2^d i) (j : ℕ)
    (start : (E' j : ℝ) ≤ 2*(U j-F j)) :
    ∀ k, j ≤ k → (E' k : ℝ) ≤ 2*U k := by
  have barrier (k : ℕ) (hk : j ≤ k) : (E' k : ℝ) - 1 < 2*(U k-F k) := by
    induction k, hk using Nat.le_induction with
    | base => linarith only [start]
    | succ i hi ih =>
      have hn : (2:ℤ)^d i * E' (i+1) + 1 ≤ 3*E' i + 2^d i := near i
      have hr : (2:ℝ)^d i * (E' (i+1) : ℝ) + 1 ≤ 3*(E' i : ℝ) + 2^d i := by
        exact_mod_cast hn
      apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^d i by positivity)
      linarith only [ih, hr, w.fr i, w.rate i]
  intro k hk
  linarith only [barrier k hk, w.flo k]

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise

def advance (d : ℕ) (q a : ℤ) : ℤ :=
  - ((-(3*a+2*q-2)) / 2^d)

def trial (d : ℕ → ℕ) (q : ℕ → ℤ) (s : ℤ) : ℕ → ℤ
  | 0 => s
  | i+1 => advance (d i) (q i) (trial d q s i)

private theorem advance_bounds (d : ℕ) (q a : ℤ) :
    3*a+2*q-2 ≤ 2^d*advance d q a ∧ 2^d*advance d q a < 3*a+2*q-2+2^d := by
  let n := -(3*a+2*q-2)
  let p := (2:ℤ)^d
  have pp : 0 < p := by dsimp [p]; positivity
  have div := Int.emod_add_mul_ediv n p
  have lo := Int.emod_nonneg n pp.ne'
  have hi := Int.emod_lt_of_pos n pp
  change 3*a+2*q-2 ≤ p * -(n / p) ∧ p * -(n / p) < 3*a+2*q-2 + p
  have eq : n=-(3*a+2*q-2) := rfl
  constructor <;> linarith only [div, lo, hi, eq]

theorem advance_mono (d : ℕ) (q : ℤ) : Monotone (advance d q) := by
  intro a b ab
  by_contra! rev
  have gap : advance d q b+1 ≤ advance d q a := by omega
  have scale := mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ (2:ℤ)^d)
  linarith only [scale, (advance_bounds d q a).2, (advance_bounds d q b).1, ab]

theorem trial_steps (d X : ℕ → ℕ) (q : ℕ → ℤ) (s : ℤ)
    (id : ∀ i, q i = 3*(X i:ℤ)+1-2^d i*(X (i+1):ℤ))
    (E' : ℕ → ℤ) (eq : ∀ i, E' i = 2*(X i:ℤ)+trial d q s i) :
    (∀ i, 3*E' i ≤ 2^d i*E' (i+1)) ∧ ∀ i, 2^d i*E' (i+1) < 3*E' i+2^d i := by
  have both (i : ℕ) :
      3*E' i ≤ 2^d i*E' (i+1) ∧ 2^d i*E' (i+1) < 3*E' i+2^d i := by
    rw [eq i, eq (i+1), trial]
    obtain ⟨lo,hi⟩ := advance_bounds (d i) (q i) (trial d q s i)
    constructor <;> linarith only [lo, hi, id i]
  exact ⟨fun i => (both i).1, fun i => (both i).2⟩

theorem trial_start (z x h : ℕ) :
    let s := (2*(z:ℤ))/2^h + 1-2*(x:ℤ)
    2*(z:ℤ) < 2^h*(2*(x:ℤ)+s) ∧ ∀ y : ℤ, 2*(z:ℤ) < 2^h*y → 2*(x:ℤ)+s ≤ y := by
  let n := 2*(z:ℤ)
  let p := (2:ℤ)^h
  have pp : 0 < p := by dsimp [p]; positivity
  have div := Int.emod_add_mul_ediv n p
  have lo := Int.emod_nonneg n pp.ne'
  have hi := Int.emod_lt_of_pos n pp
  change n < p*(2*(x:ℤ)+(n/p+1-2*(x:ℤ))) ∧ ∀ y : ℤ, n < p*y → 2*(x:ℤ)+(n/p+1-2*(x:ℤ)) ≤ y
  constructor
  · linarith only [div, hi]
  · intro y hy
    by_contra! contra
    have less : y ≤ n/p := by omega
    have scale := mul_le_mul_of_nonneg_left less pp.le
    linarith only [scale, div, lo, hy]


end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open Function TieCost
variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}
theorem World.test (w : World P S E d K U F B)
    (X : ℕ → ℕ) (base : ∀ i, Visit P K U i (X i) 0)
    (q : ℕ → ℤ) (charge : ∀ i, q i = 3*(X i:ℤ)+1-2^d i*(X (i+1):ℤ))
    (s : ℤ) :
    ((∀ i, (trial d q s i : ℝ) ≤ 2*B) ↔
      ∃ Q : ℕ → ℤ, 2*(X 0:ℤ)+s ≤ Q 0 ∧
        (∀ i, (Q i:ℝ) ≤ 2*U i) ∧ ∀ i, 3*Q i ≤ 2^d i*Q (i+1)) ∧
    ((∃ j, (trial d q s j : ℝ) ≤ 2-2*B) → ∀ i, (trial d q s i : ℝ) ≤ 2*B) := by
  let V (i : ℕ) := 2*(X i:ℤ)+trial d q s i
  obtain ⟨up,greedy⟩ := trial_steps d X q s charge V (fun _ => rfl)
  have pay (i : ℕ) : (V i:ℝ)=2*(X i:ℝ)+(trial d q s i:ℝ) := by simp [V]
  have pr (i : ℕ) : 1 < U i-(X i:ℝ) ∧ U i-(X i:ℝ) ≤ B := by
    obtain ⟨l,u⟩ := w.price (base i)
    rw [(base i).2,pow_zero,one_mul] at l
    rw [pow_zero,div_one] at u
    exact ⟨l,u.trans (w.fhi i)⟩
  have lift (i : ℕ) : 3*(V i:ℝ) ≤ 2^d i*(V (i+1):ℝ) := by exact_mod_cast up i
  have toUpper (bd : ∀ i, (V i:ℝ) ≤ 2*U i) (i : ℕ) :
      (trial d q s i:ℝ) ≤ 2*B := by linarith only [pay i,bd i,(pr i).2]
  refine ⟨⟨fun bd => ⟨V,le_rfl,?_,up⟩,?_⟩,?_⟩
  · have h := w.below_of_margin (fun i => (V i:ℝ)/2)
      (fun i => by linarith only [lift i])
      (fun i => by linarith only [bd i,pay i,(pr i).1])
    intro i
    have := h i
    linarith
  · rintro ⟨Q,start,cap,step⟩
    apply toUpper
    have le (i : ℕ) : V i ≤ Q i := by
      induction i with
      | zero => exact start
      | succ i ih =>
        by_contra! gt
        have h := mul_le_mul_of_nonneg_left (show Q (i+1)+1 ≤ V (i+1) by omega)
          (show (0:ℤ) ≤ 2^d i by positivity)
        linarith only [greedy i,step i,h,ih]
    exact fun i => le_trans (by exact_mod_cast le i : (V i:ℝ) ≤ Q i) (cap i)
  rintro ⟨j,win⟩
  have later := w.low_safe V greedy j (by linarith only [pay j,win,(pr j).1,w.fhi j])
  apply toUpper
  intro i
  by_cases late : j ≤ i
  · exact later _ late
  have early (k : ℕ) (hk : k ≤ j) : (V k:ℝ) ≤ 2*U k := by
    induction hk using Nat.decreasingInduction with
    | self => exact later _ le_rfl
    | of_succ k hk ih =>
      have m := mul_le_mul_of_nonneg_left ih (show (0:ℝ) ≤ 2^d k by positivity)
      linarith only [m,w.rate k,lift k]
  exact early _ (by omega)
end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open TieCost

variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}
variable {i x y l h : ℕ}

/-- The six unit residues modulo nine have parents of gap at most four. -/
private theorem unit_preimage (y : ℕ) (yo : y%2=1) (yu : y%3 ≠ 0) :
    ∃ x e : ℕ, x%2=1 ∧ x%3 ≠ 0 ∧ e ≤ 4 ∧ 2^e*y=3*x+1 := by
  rcases (show y%9=2 ∨ y%9=8 ∨ y%9=1 ∨ y%9=4 ∨ y%9=5 ∨ y%9=7 by omega) with
    h | h | h | h | h | h
  · exact ⟨(2*y-1)/3, 1, by omega⟩
  · exact ⟨(2*y-1)/3, 1, by omega⟩
  · exact ⟨(4*y-1)/3, 2, by omega⟩
  · exact ⟨(4*y-1)/3, 2, by omega⟩
  · exact ⟨(8*y-1)/3, 3, by omega⟩
  · exact ⟨(16*y-1)/3, 4, by omega⟩

private theorem compare_exp {a b x y : ℕ} (xo : x%2=1) (eq : 2^a*x=2^b*y) : b ≤ a := by
  by_contra! h
  have hd : 2^(a+1) ∣ 2^a*x := by
    rw [eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _
  rw [pow_succ] at hd
  have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) hd
  omega

private theorem World.parent_price (w : World P S E d K U F B)
    (px : P i x) (vy : Visit P K U (i+1) y h) (eq : S x = y) :
    (2:ℝ)^d i * K x = 2^(E x+h) * U i := by
  have step := w.jump px
  rw [eq, vy.2, ← mul_assoc, ← pow_add] at step
  have cost := w.rate i
  linarith only [congrArg (fun r => (2:ℝ)^d i * r) step,
    congrArg (fun r => (2:ℝ)^(E x+h) * r) cost]

/-- Every unit visitor has an actual unit parent at most three levels higher. -/
theorem World.parent (w : World P S E d K U F B) (v : Visit P K U (i+1) y h)
    (unit : y%3 ≠ 0) : ∃ x l, Visit P K U i x l ∧ x%3 ≠ 0 ∧ S x = y ∧ l ≤ h+3 := by
  obtain ⟨x, e, xo, xu, he, hx⟩ := unit_preimage y (w.odd v.1) unit
  have step := (w.trueStep xo).trans hx.symm
  have same := Nat.le_antisymm (compare_exp (w.odd v.1) step.symm)
    (compare_exp (w.stepOdd xo) step)
  subst e
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) step
  have px := w.prev (i:=i) xo (eq.symm ▸ v.1)
  have pay := w.parent_price px v eq
  have le : d i ≤ E x+h := by
    have cost := mul_le_mul_of_nonneg_left (w.least px xu) (show (0:ℝ) ≤ 2^d i by positivity)
    rw [pay] at cost
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      (le_of_mul_le_mul_right cost (w.pos i))
  refine ⟨x, E x+h-d i, ⟨px, ?_⟩, xu, eq, ?_⟩
  · apply mul_left_cancel₀ (show (2:ℝ)^d i ≠ 0 by positivity)
    rw [pay, ← mul_assoc, ← pow_add, Nat.add_sub_of_le le]
  · have := w.lo i
    omega

/-- The normalized values of a parent and its successor differ by the
parent's exact additive term. -/
theorem World.parent_identity (w : World P S E d K U F B) (vx : Visit P K U i x l)
    (vy : Visit P K U (i+1) y h) (eq : S x = y) :
    3*(x:ℝ)/2^l + 1/2^l = 2^d i*((y:ℝ)/2^h) := by
  have pay := w.parent_price vx.1 vy eq
  rw [vx.2, ← mul_assoc, ← pow_add] at pay
  have hp := mul_right_cancel₀ (w.pos i).ne' pay
  have ht : (2:ℝ)^E x * (y:ℝ) = 3*(x:ℝ)+1 := by
    rw [← eq]
    exact_mod_cast w.val vx.1
  rw [← add_div, ← ht, ← mul_div_assoc]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [pow_add, pow_add] at hp
  linarith only [congrArg (fun a => a*(y:ℝ)) hp]

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open Function TieCost
variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}
variable {i x h : ℕ}

/-- Lift a lower normalized price back to the preceding phase whenever
the available unit parent is low enough. -/
theorem World.improve (w : World P S E d K U F B) (vx : Visit P K U i x h)
    {l y : ℕ} (vy : Visit P K U (i+1) y l) (unit : y%3 ≠ 0)
    (le : (y:ℝ)/2^l ≤ (S x:ℝ)/2^(h+d i-E x))
    (high : l+3 < h) :
    ∃ z r, Visit P K U i z r ∧ z%3 ≠ 0 ∧ r ≤ l+3 ∧ (z:ℝ)/2^r < (x:ℝ)/2^h := by
  obtain ⟨z,r,vz,u,e,lr⟩ := w.parent vy unit
  refine ⟨z,r,vz,u,lr,?_⟩
  have old := w.parent_identity vx (w.toTrack.move vx (Nat.add_sub_of_le (w.count vx))) rfl
  have better := w.parent_identity vz vy e
  have strict : (1:ℝ)/2^h < 1/2^r := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  rw [mul_div_assoc] at old better
  linarith only [old,better,strict,mul_le_mul_of_nonneg_left le (show (0:ℝ) ≤ 2^d i by positivity)]

/-- Either a high visitor can be replaced at no more than L levels by a
strictly cheaper normalized unit, or its defect is forced small. -/
theorem World.trim (w : World P S E d K U F B) (H t : ℕ)
    (vx : Visit P K U i x h) (high : H+3*t < h) :
    (∃ z r, Visit P K U i z r ∧ z%3 ≠ 0 ∧ r ≤ H+3*t ∧ (z:ℝ)/2^r < (x:ℝ)/2^h) ∨
    U i - (x:ℝ)/2^h ≤ F i * (1/(2:ℝ)^H + (1-1/(3*B))^t) := by
  have bp : 1 ≤ B := (w.flo 0).trans (w.fhi 0)
  let g : ℝ := 1-1/(3*B)
  have gp : 0 ≤ g := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by linarith : (0:ℝ) < 3*B)).mpr (by linarith)
  induction t generalizing i x h with
  | zero =>
    right
    rw [pow_zero]
    exact (w.price vx).2.trans (le_mul_of_one_le_right (by linarith [w.flo i]) (by
      have : 0 < 1/(2:ℝ)^H := by positivity
      linarith))
  | succ t ih =>
    let m := h+d i-E x
    have next : Visit P K U (i+1) (S x) m := w.toTrack.move vx (Nat.add_sub_of_le (w.count vx))
    have pull {z r : ℕ} (vz : Visit P K U (i+1) z r) (u : z%3 ≠ 0)
        (low : r ≤ H+3*t) (le : (z:ℝ)/2^r ≤ (S x:ℝ)/2^m) :
        ∃ y l, Visit P K U i y l ∧ y%3 ≠ 0 ∧ l ≤ H+3*(t+1) ∧ (y:ℝ)/2^l < (x:ℝ)/2^h := by
      obtain ⟨y,l,v,u1,m1,l1⟩ := w.improve vx vz u le (by omega)
      exact ⟨y,l,v,u1,by omega,l1⟩
    by_cases low : m ≤ H+3*t
    · exact Or.inl (pull next (w.next vx.1).2 low le_rfl)
    rcases ih next (by omega) with ⟨z,r,v,u,lo,l⟩ | bd
    · exact Or.inl (pull v u lo l.le)
    right
    have eq := w.parent_identity vx next rfl
    rw [mul_div_assoc] at eq
    have small : (1:ℝ)/2^h ≤ 1/2^H :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have decay : 2^d i*F (i+1) ≤ 3*F i*g := by
      have lim : (3:ℝ)*F i*(1/(3*B)) ≤ 1 := by
        rw [←mul_div_assoc]
        exact (div_le_iff₀ (by linarith : (0:ℝ) < 3*B)).mpr (by linarith [w.fhi i])
      unfold g
      linarith only [w.fr i, lim]
    change _ ≤ F i * (1/(2:ℝ)^H + g^(t+1))
    change _ ≤ F (i+1) * (1/(2:ℝ)^H + g^t) at bd
    rw [pow_succ]
    linarith only [eq,small,w.rate i,
      congrArg (fun r : ℝ => r*(1/(2:ℝ)^H)) (w.fr i),
      mul_le_mul_of_nonneg_left bd (show (0:ℝ) ≤ 2^d i by positivity),
      mul_le_mul_of_nonneg_right decay (pow_nonneg gp t)]


theorem exists_cut (B : ℝ) (bp : 1 ≤ B) :
    ∃ H t : ℕ, B*(1/(2:ℝ)^H + (1-1/(3*B))^t) ≤ 1 := by
  have pos : (0:ℝ) < B := by linarith
  have small : 0 < 1/(2*B) := by positivity
  obtain ⟨H,hH⟩ := exists_pow_lt_of_lt_one small (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one small
    (show 1-1/(3*B) < 1 from sub_lt_self _ (by positivity))
  rw [div_pow,one_pow] at hH
  refine ⟨H,t,?_⟩
  linarith only [(lt_div_iff₀ (by positivity)).mp hH, (lt_div_iff₀ (by positivity)).mp ht]

/-- Uniform height cutoff for every normalized minimum, with no bound
on the height of the original mark. The replacement is even a unit. -/
theorem World.cut (w : World P S E d K U F B) {H t : ℕ}
    (fee : B*(1/(2:ℝ)^H + (1-1/(3*B))^t) ≤ 1)
    (vx : Visit P K U i x h) (high : H+3*t < h) :
    ∃ z r, Visit P K U i z r ∧ z%3 ≠ 0 ∧ r ≤ H+3*t ∧ (z:ℝ)/2^r < (x:ℝ)/2^h := by
  rcases w.trim H t vx high with win | bd
  · exact win
  obtain ⟨z,pz,price,unit⟩ := w.base i
  have vz : Visit P K U i z 0 := ⟨pz,by simpa only [pow_zero,one_mul] using price⟩
  have bp := (w.flo 0).trans (w.fhi 0)
  have gp : 0 ≤ 1-1/(3*B) :=
    sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℝ) < 3*B)).mpr (by linarith))
  have cap := bd.trans ((mul_le_mul_of_nonneg_right (w.fhi i)
    (by positivity : 0 ≤ 1/(2:ℝ)^H+(1-1/(3*B))^t)).trans fee)
  refine ⟨z,0,vz,unit,Nat.zero_le _,?_⟩
  rw [pow_zero,div_one]
  linarith only [cap, price,(w.price vz).1]

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open TieCost

/-- Least strict integer threshold over the unit visitors at a phase. -/
def Threshold (P : ℕ → ℕ → Prop) (K U : ℕ → ℝ) (i : ℕ) (L : ℤ) : Prop :=
  (∃ z h, Visit P K U i z h ∧ z%3 ≠ 0 ∧ L = 2*(z:ℤ)/2^h+1) ∧
    ∀ z h, Visit P K U i z h → z%3 ≠ 0 → L ≤ 2*(z:ℤ)/2^h+1

private theorem threshold_round (z h : ℕ) (a : ℤ) (eq : a = 2*(z:ℤ)/2^h+1) :
    (a:ℝ)-1 ≤ 2*((z:ℝ)/2^h) ∧ 2*((z:ℝ)/2^h)+1/2^h ≤ (a:ℝ) := by
  have lower : (a-1)*2^h ≤ 2*(z:ℤ) := by
    rw [eq, add_sub_cancel_right]
    exact Int.ediv_mul_le _ (by positivity)
  have strict : 2*(z:ℤ) < 2^h*a := by
    simpa only [eq, Nat.cast_zero, mul_zero, zero_add, sub_zero] using (trial_start z 0 h).1
  have upper : 2*(z:ℤ)+1 ≤ a*2^h := by rw [mul_comm a]; omega
  have hp : (0:ℝ) < 2^h := by positivity
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ hp]
    exact_mod_cast lower
  · rw [← mul_div_assoc, ← add_div, div_le_iff₀ hp]
    exact_mod_cast upper

variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}
variable {i : ℕ} {L M : ℤ}

/-- Consecutive minimum unit thresholds have only this interval of signed differences. -/
theorem World.letter_range (w : World P S E d K U F B)
    (left : Threshold P K U i L) (right : Threshold P K U (i+1) M) :
    1-(2:ℤ)^d i ≤ 3*L-2^d i*M ∧ 3*L-2^d i*M ≤ 2 := by
  have positive : (0:ℝ) < 2^d i := by positivity
  constructor
  · obtain ⟨z,h,vz,_,val⟩ := left.1
    let t := h+d i-E z
    have vy : Visit P K U (i+1) (S z) t := w.toTrack.move vz (Nat.add_sub_of_le (w.count vz))
    have openL := (threshold_round z h L val).2
    let a : ℤ := 2*(S z:ℤ)/2^t+1
    have ma : (M:ℝ) ≤ (a:ℝ) := by exact_mod_cast right.2 (S z) t vy (w.next vz.1).2
    have weak := (threshold_round (S z) t a rfl).1
    have lower : (M:ℝ)-1 ≤ 2*((S z:ℝ)/2^t) := by linarith only [ma, weak]
    have scale := mul_le_mul_of_nonneg_left lower positive.le
    have step := w.parent_identity vz vy rfl
    have slack : (0:ℝ) < 1/2^h := by positivity
    have strict : (2:ℝ)^d i*((M:ℝ)-1) < 3*L := by
      simp only [div_eq_mul_inv] at step scale slack openL
      linarith only [step, scale, slack, openL]
    have ints : (2:ℤ)^d i*(M-1) < 3*L := by exact_mod_cast strict
    rw [mul_sub, mul_one] at ints
    omega
  · obtain ⟨y,t,vy,uy,val⟩ := right.1
    obtain ⟨z,h,vz,uz,edge,_⟩ := w.parent vy uy
    let a : ℤ := 2*(z:ℤ)/2^h+1
    have la : (L:ℝ) ≤ (a:ℝ) := by exact_mod_cast left.2 z h vz uz
    have weak := (threshold_round z h a rfl).1
    have openM := (threshold_round y t M val).2
    have slack : (0:ℝ) < 1/2^t := by positivity
    have upper : 2*((y:ℝ)/2^t) < M := by linarith only [openM,slack]
    have scale := mul_lt_mul_of_pos_left upper positive
    have step := w.parent_identity vz vy edge
    have parentSlack : (0:ℝ) < 1/2^h := by positivity
    have strict : 3*((L:ℝ)-1) < 2^d i*M := by
      simp only [div_eq_mul_inv] at step scale weak parentSlack
      linarith only [la, weak, step, scale, parentSlack]
    have ints : (3:ℤ)*(L-1) < 2^d i*M := by exact_mod_cast strict
    omega

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open TieCost

variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}

/-- Strict comparison of normalized marks gives weak comparison of their
first admissible integer openings. -/
private theorem opening_le {z h y l : ℕ} (lt : (z:ℝ)/2^h < (y:ℝ)/2^l) :
    2*(z:ℤ)/2^h + 1 ≤ 2*(y:ℤ)/2^l + 1 := by
  let L := 2*(y:ℤ)/2^l + 1
  have hy : 2*(y:ℤ) < 2^l*L := by
    simpa only [Int.natCast_zero, mul_zero, sub_zero, zero_add, L] using
      (trial_start y 0 l).1
  have hy' : 2 * ((y:ℝ)/2^l) < (L:ℝ) := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm _ ((2:ℝ)^l)]
    exact_mod_cast hy
  have hz' := (mul_lt_mul_of_pos_left lt (show (0:ℝ) < 2 by norm_num)).trans hy'
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm _ ((2:ℝ)^h)] at hz'
  have hz : 2*(z:ℤ) < 2^h*L := by exact_mod_cast hz'
  simpa only [Int.natCast_zero, mul_zero, sub_zero, zero_add, L] using
    (trial_start z 0 h).2 L hz

/-- The threshold has a unit witness within the uniform height cutoff.
Ties at equal rounded openings may be resolved by the lower visitor. -/
theorem World.low_threshold (w : World P S E d K U F B) {H t : ℕ}
    (fee : B*(1/(2:ℝ)^H + (1-1/(3*B))^t) ≤ 1) (i : ℕ) :
    ∃ L, Threshold P K U i L ∧ ∃ z h, Visit P K U i z h ∧ z%3 ≠ 0 ∧
      h ≤ H+3*t ∧ L = 2*(z:ℤ)/2^h+1 := by
  classical
  let f (z h : ℕ) : ℤ := 2*(z:ℤ)/2^h
  let p (k : ℕ) := ∃ z h, Visit P K U i z h ∧ z%3 ≠ 0 ∧ h ≤ H+3*t ∧ (f z h).toNat = k
  obtain ⟨x, px, hx, ux⟩ := w.base i
  have ex : ∃ k, p k := ⟨_, x, 0, ⟨px, by simpa using hx⟩, ux, Nat.zero_le _, rfl⟩
  obtain ⟨z, h, vz, uz, bh, eq⟩ := Nat.find_spec ex
  have least (y l : ℕ) (vy : Visit P K U i y l) (uy : y%3 ≠ 0) (bl : l ≤ H+3*t) :
      f z h + 1 ≤ f y l + 1 := by
    have hy := Nat.find_min' ex (m := (f y l).toNat) ⟨y,l,vy,uy,bl,rfl⟩
    have nn : 0 ≤ f y l := Int.ediv_nonneg (by positivity) (by positivity)
    omega
  refine ⟨f z h + 1, ⟨⟨z,h,vz,uz,rfl⟩, ?_⟩, z,h,vz,uz,bh,rfl⟩
  intro y l vy uy
  rcases le_or_gt l (H+3*t) with bl | high
  · exact least y l vy uy bl
  obtain ⟨u, r, vu, uu, br, lt⟩ := w.cut fee vy high
  exact (least u r vu uu br).trans (opening_le lt)

/-- The threshold lies between the cost floor and the strict upper bound
from any height-zero unit. -/
theorem World.threshold_bounds (w : World P S E d K U F B) {i : ℕ} {L : ℤ}
    (hl : Threshold P K U i L) : 2*(U i-B) < (L:ℝ) ∧ (L:ℝ) ≤ 2*U i - 1 := by
  constructor
  · obtain ⟨z,h,vz,_,eq⟩ := hl.1
    have hz : 2*(z:ℤ) < 2^h*L := by
      rw [eq]
      simpa only [Int.natCast_zero, mul_zero, sub_zero, zero_add] using
        (trial_start z 0 h).1
    have hz' : 2 * ((z:ℝ)/2^h) < (L:ℝ) := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm _ ((2:ℝ)^h)]
      exact_mod_cast hz
    linarith only [hz', (w.price vz).2, w.fhi i]
  · obtain ⟨x, px, hx, ux⟩ := w.base i
    have vx : Visit P K U i x 0 := ⟨px, by simpa using hx⟩
    have hL := hl.2 x 0 vx ux
    rw [pow_zero, Int.ediv_one] at hL
    have he : (L:ℝ) ≤ 2*(x:ℝ)+1 := by exact_mod_cast hL
    linarith only [he, hx, (w.price vx).1]

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise

def tick (d : ℕ) (c u : ℤ) : ℤ := -((-(3*u+c))/2^d)

def dial (d : ℕ → ℕ) (c : ℕ → ℤ) (cap : ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => if tick (d i) (c i) (dial d c cap i) ≤ cap then
      tick (d i) (c i) (dial d c cap i) else 0

def resets (d : ℕ → ℕ) (c : ℕ → ℤ) (cap : ℤ) : Prop :=
  ∀ k : ℕ, ∃ i ≥ k, cap < tick (d i) (c i) (dial d c cap i)

theorem tick_step (d : ℕ) (c u : ℤ) :
    3*u+c ≤ 2^d*tick d c u ∧ 2^d*tick d c u < 3*u+c+2^d := by
  let n := -(3*u+c)
  let p := (2:ℤ)^d
  have pp : 0 < p := by dsimp [p]; positivity
  have div := Int.emod_add_mul_ediv n p
  have lo := Int.emod_nonneg n pp.ne'
  have hi := Int.emod_lt_of_pos n pp
  change 3*u+c ≤ p * -(n / p) ∧ p * -(n / p) < 3*u+c+p
  have eq : n=-(3*u+c) := rfl
  constructor <;> linarith only [div, lo, hi, eq]

theorem dial_bound (d : ℕ → ℕ) (c : ℕ → ℤ) (cap : ℤ) (pos : 0 ≤ cap)
    (low : ∀ i, 1-(2:ℤ)^d i ≤ c i) (i : ℕ) :
    0 ≤ dial d c cap i ∧ dial d c cap i ≤ cap := by
  induction i with
  | zero => exact ⟨le_rfl,pos⟩
  | succ i ih =>
    rw [dial]
    split_ifs with h
    · refine ⟨?_,h⟩
      by_contra! neg
      have val := mul_le_mul_of_nonneg_left (show tick (d i) (c i) (dial d c cap i) ≤ -1 by omega)
        (show (0:ℤ) ≤ 2^d i by positivity)
      linarith only [val,(tick_step (d i) (c i) (dial d c cap i)).1, low i, ih.1]
    · exact ⟨le_rfl,pos⟩

variable {d : ℕ → ℕ} {L c : ℕ → ℤ} {cap : ℤ}

/-- The first reset after a viable launch returns the excess to zero.
Greediness then keeps it below the viable comparison forever. -/
theorem no_resets (low : ∀ i, 1-(2:ℤ)^d i ≤ c i)
    (label : ∀ i, c i = 3*L i-2^d i*L (i+1)) (Q : ℕ → ℤ) (k : ℕ)
    (start : L k ≤ Q k)
    (step : ∀ i, k ≤ i → 3*Q i ≤ 2^d i*Q (i+1))
    (bd : ∀ i, k ≤ i → Q i ≤ L i+cap) :
    ¬ resets d c cap := by
  intro inf
  have next (i : ℕ) (after : k ≤ i) (h : L i + dial d c cap i ≤ Q i) :
      L (i+1)+tick (d i) (c i) (dial d c cap i) ≤ Q (i+1) := by
    by_contra! tooLarge
    have gap : Q (i+1)+1 ≤ L (i+1)+tick (d i) (c i) (dial d c cap i) := by omega
    have mul := mul_le_mul_of_nonneg_left gap (show (0:ℤ) ≤ 2^d i by positivity)
    linarith only [h,mul,step i after,label i,(tick_step (d i) (c i) (dial d c cap i)).2]
  have la (j : ℕ) (jk : k ≤ j) : L j ≤ Q j := by
    induction j,jk using Nat.le_induction with
    | base => exact start
    | succ j hj ih =>
      by_contra! h
      have mul := mul_le_mul_of_nonneg_left (show Q (j+1)+1 ≤ L (j+1) by omega)
        (show (0:ℤ) ≤ 2^d j by positivity)
      linarith only [mul,step j hj,label j,ih,low j]
  obtain ⟨a,ka,reset⟩ := inf k
  have follows (j : ℕ) (jk : a+1 ≤ j) : L j+dial d c cap j ≤ Q j := by
    induction j,jk using Nat.le_induction with
    | base =>
      rw [dial,ite_eq_right (not_le.mpr reset),add_zero]
      exact la _ (by omega)
    | succ j hj ih =>
      have m := next j (by omega) ih
      have bound := bd (j+1) (by omega)
      rw [dial,ite_eq_left (by omega)]
      exact m
  obtain ⟨i,ki,ex⟩ := inf (a+1)
  have hit := next i (by omega) (follows i ki)
  have lim := bd (i+1) (by omega)
  omega

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open TieCost Function

/-- Q is twice the comparison. The initial visitor need not be a unit. -/
def Opening (P : ℕ → ℕ → Prop) (d : ℕ → ℕ) (K U : ℕ → ℝ) : Prop :=
  ∃ k z h, Visit P K U k z h ∧ ∃ Q : ℕ → ℤ, 2*(z:ℤ) < 2^h*Q k ∧
    ∀ i, k ≤ i → (Q i:ℝ) ≤ 2*U i ∧ 3*Q i ≤ 2^d i*Q (i+1)

def code (d : ℕ → ℕ) (L : ℕ → ℤ) (i : ℕ) : ℤ := 3*L i-2^d i*L (i+1)

variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℕ}
variable {L : ℕ → ℤ}

theorem World.reset_test (w : World P S E d K U F B)
    (least : ∀ i, Threshold P K U i (L i)) :
    resets d (code d L) (2*B) ↔ ¬ Opening P d K U := by
  let c := code d L
  have low (i : ℕ) : 1-(2:ℤ)^d i ≤ c i := (w.letter_range (least i) (least (i+1))).1
  constructor
  · rintro inf ⟨k,z,h,vz,Q,adm,valid⟩
    let t := h+d k-E z
    have he : E z+t=h+d k := Nat.add_sub_of_le (w.count vz)
    have vy := w.toTrack.move vz he
    have ad : 2*(S z:ℤ) < 2^t*Q (k+1) := by
      apply lt_of_mul_lt_mul_left (a := (2:ℤ)^E z) _ (by positivity)
      have jump : (2:ℤ)^E z*(S z:ℤ)=3*z+1 := by exact_mod_cast w.val vz.1
      calc
        2^E z*(2*(S z:ℤ)) = 2*(2^E z*(S z:ℤ)) := by ring
        _ < 3*(2^h*Q k) := by rw [jump]; omega
        _ = 2^h*(3*Q k) := by ring
        _ ≤ 2^h*(2^d k*Q (k+1)) := mul_le_mul_of_nonneg_left (valid k le_rfl).2 (by positivity)
        _ = 2^E z*(2^t*Q (k+1)) := by rw [←mul_assoc,←pow_add,←he,pow_add,mul_assoc]
    have start : L (k+1) ≤ Q (k+1) := by
      refine ((least (k+1)).2 _ _ vy (w.next vz.1).2).trans ?_
      simpa using (trial_start (S z) 0 t).2 _ ad
    refine no_resets low (L:=L) (fun _ => rfl) Q (k+1) start
      (fun i hi => (valid i (by omega)).2) ?_ inf
    intro i hi
    exact_mod_cast (show (Q i:ℝ) ≤ (L i:ℝ)+2*(B:ℝ) by
      linarith only [(valid i (by omega)).1,(w.threshold_bounds (least i)).1])
  intro no
  by_contra never
  change ¬ resets d c (2*B) at never
  unfold resets at never
  push Not at never
  obtain ⟨k,after⟩ := never
  let R := dial d c (2*B)
  have br (i : ℕ) : 0 ≤ R i ∧ R i ≤ 2*B := dial_bound _ _ _ (by positivity) low i
  let Q := fun i => L i + R i
  have step (i : ℕ) (hi : k ≤ i) : 3*Q i ≤ 2^d i*Q (i+1) := by
    have rt : R (i+1) = tick (d i) (c i) (R i) := by unfold R;rw [dial,ite_eq_left (after i hi)]
    have eq : c i = 3*L i-2^d i*L (i+1) := rfl
    unfold Q
    rw [rt]
    linarith only [eq,(tick_step (d i) (c i) (R i)).1]
  obtain ⟨z,h,vz,_,eq⟩ := (least k).1
  have adm : 2*(z:ℤ) < 2^h*Q k := by
    have start : 2*(z:ℤ) < 2^h*L k := by rw [eq]; simpa using (trial_start z 0 h).1
    exact start.trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (br k).1) (by positivity))
  let V (i : ℕ) : ℝ := if k ≤ i then (Q i:ℝ)/2 else 0
  have grow (i : ℕ) : 3*V i ≤ 2^d i*V (i+1) := by
    unfold V
    by_cases hi : k ≤ i
    · rw [ite_eq_left hi,ite_eq_left (by omega)]
      have hs : 3*(Q i:ℝ) ≤ 2^d i*(Q (i+1):ℝ) := by exact_mod_cast step i hi
      linarith only [hs]
    rw [ite_eq_right hi, mul_zero]
    split_ifs with f
    · rw [show i+1=k by omega]
      have hq : (0:ℤ) < Q k :=
        pos_of_mul_pos_right ((by positivity : (0:ℤ) ≤ 2*z).trans_lt adm) (by positivity)
      positivity
    · exact (mul_zero _).ge
  have bound := w.below_of_margin V grow (by
    intro i
    unfold V
    split_ifs
    · have hr : (R i:ℝ) ≤ 2*(B:ℝ) := by exact_mod_cast (br i).2
      simp only [Q,Int.cast_add]
      linarith only [hr,(w.threshold_bounds (least i)).2]
    · exact add_nonneg (w.pos i).le (Nat.cast_nonneg B))
  apply no
  refine ⟨k,z,h,vz,Q,adm,fun i hi => ⟨?_,step _ hi⟩⟩
  have hb := bound i
  unfold V at hb
  rw [ite_eq_left hi] at hb
  linarith only [hb]

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise

open Function Erdos1135.Tao HLPhaseBudget
variable {a i z h : ℕ} {b : ℤ} {n d : Seq} {B : ℝ}

theorem world_tail (r : Row a b n d) (i : ℕ)
    (small : ∀ j, i ≤ j → ∀ k, cost n j k ≤ B) :
    ∃ F, World (fun j => TieCost.present a b (i+j)) syracuse syracuseExponent
      (fun j => d (i+j)) K (fun j => K (n (i+j))) F B := by
  have tr := TieCost.track r i
  obtain ⟨F,lo,hi,rate⟩ := cost_limit tr (fun j => cost n (i+j))
    (fun j => r.cost_step (i+j)) (fun j => by simp [cost])
    (fun j => small _ (by omega))
  refine ⟨F,tr,?_,fun {_} _ => Nat.odd_iff.mp (syracuse_odd _),
    fun {_} _ => two_pow_syracuseExponent_mul_syracuse _,lo,hi,rate⟩
  intro j x hx after
  have o : Odd x := Nat.odd_iff.mpr hx
  refine ⟨o,?_⟩
  apply (shortcutOddOffset_iff_of_iterate (syracuseExponent x)).mp
  obtain ⟨u,t⟩ := shortcut_syracuse_return o
  rw [u,t,Nat.cast_one]
  simpa only [Nat.cast_succ, Nat.cast_add, add_assoc, Nat.add_succ] using after.2


def charge (n d : Seq) (i : ℕ) : ℤ :=
  3*(n i:ℤ)+1-2^d i*(n (i+1):ℤ)

def seed (n : Seq) (i z h : ℕ) : ℤ := 2*(z:ℤ)/2^h+1-2*(n i:ℤ)

def counter (n d : Seq) (i z h : ℕ) : ℕ → ℤ :=
  trial (fun j => d (i+j)) (fun j => charge n d (i+j)) (seed n i z h)

theorem zero_visit (r : Row a b n d) (i : ℕ) (j : ℕ) :
    TieCost.Visit (fun k => TieCost.present a b (i+k)) K
      (fun k => K (n (i+k))) j (n (i+j)) 0 :=
  ⟨⟨(r.point _).odd,(r.point _).phase⟩,by simp⟩

theorem counter_test (r : Row a b n d) (i z h : ℕ)
    (small : ∀ j, i ≤ j → ∀ k, cost n j k ≤ B) :
    ((∀ j, (counter n d i z h j:ℝ) ≤ 2*B) ↔
      ∃ Q : ℕ → ℝ, (∀ j, i ≤ j → ∃ t : ℤ, 2*Q j=t) ∧
        (∀ j, i ≤ j → Q j ≤ K (n j)) ∧
        (∀ j, i ≤ j → 3*Q j ≤ 2^d j*Q (j+1)) ∧ (z:ℝ) < 2^h*Q i) ∧
    ((∃ j, (counter n d i z h j:ℝ) ≤ 2-2*B) →
      ∀ j, (counter n d i z h j:ℝ) ≤ 2*B) := by
  obtain ⟨F,w⟩ := world_tail r i small
  obtain ⟨test,win⟩ := w.test (fun j => n (i+j)) (zero_visit r i)
    (fun j => charge n d (i+j)) (fun j => by simp [charge,Nat.add_assoc]) (seed n i z h)
  obtain ⟨lo,minimal⟩ := trial_start z (n i) h
  refine ⟨test.trans ?_,win⟩
  constructor
  · rintro ⟨Q,start,cap,step⟩
    refine ⟨fun j => (Q (j-i):ℝ)/2, fun j _ => ⟨Q (j-i),by ring⟩,?_,?_,?_⟩
    · intro j ij
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij
      dsimp only
      rw [Nat.add_sub_cancel_left]
      linarith only [cap k]
    · intro j ij
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij
      dsimp only
      rw [Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left]
      have hq : 3*(Q k:ℝ) ≤ 2^d (i+k)*(Q (k+1):ℝ) := by exact_mod_cast step k
      linarith only [hq]
    dsimp only
    rw [Nat.sub_self]
    have hq : 2*(z:ℤ) < 2^h*Q 0 :=
      lo.trans_le (mul_le_mul_of_nonneg_left start (by positivity))
    have hq' : 2*(z:ℝ) < 2^h*(Q 0:ℝ) := by exact_mod_cast hq
    linarith only [hq']
  rintro ⟨Q,half,cap,step,start⟩
  choose V hv using (fun j => half (i+j) (by omega))
  refine ⟨V,minimal _ ?_,?_,?_⟩
  · have hv0 := hv 0
    rw [Nat.add_zero] at hv0
    exact_mod_cast (show 2*(z:ℝ) < 2^h*(V 0:ℝ) by rw [←hv0];linarith only [start])
  · intro j
    rw [←hv]
    exact mul_le_mul_of_nonneg_left (cap _ (by omega)) (by norm_num)
  intro j
  have hn := hv (j+1)
  rw [←Nat.add_assoc] at hn
  exact_mod_cast (show 3*(V j:ℝ) ≤ 2^d (i+j)*(V (j+1):ℝ) by
    rw [←hv,←hn];linarith only [step (i+j) (by omega)])

theorem counter_escape (r : Row a b n d)
    (small : ∀ j, i ≤ j → ∀ k, cost n j k ≤ B)
    (o : Odd z) (phase : ShortcutOddOffset a z (b+i))
    (price : K z = 2^h*K (n i)) {y : ℕ} {p : ℤ} (yo : Odd y)
    (yp : ShortcutOddOffset a y p)
    (large : ∀ N J : ℕ, ∃ k : ℕ, J ≤ k ∧ N < syracuseExponent (syracuse^[k] y)) :
    (∃ j, 2*B < (counter n d i z h j:ℝ)) ∧
      ∀ j, 2-2*B < (counter n d i z h j:ℝ) := by
  obtain ⟨test,win⟩ := counter_test r i z h small
  have no : ¬ ∀ j, (counter n d i z h j:ℝ) ≤ 2*B := by
    intro ok
    obtain ⟨Q,half,cap,step,adm⟩ := test.mp ok
    obtain ⟨N,_,all⟩ := common_gaps r small Q half cap step o phase price adm
    obtain ⟨J,bound⟩ := all p y yo yp
    obtain ⟨k,jk,big⟩ := large N J
    exact big.not_ge (bound _ jk)
  refine ⟨?_,fun j => lt_of_not_ge fun bad => no (win ⟨j,bad⟩)⟩
  push Not at no
  exact no

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open TieCost Erdos1135.Tao HLPhaseBudget Function

variable {a i : ℕ} {n d : Seq} {b : ℤ} {B : ℕ}

def phaseOpening (a : ℕ) (b : ℤ) (n d : Seq) (i : ℕ) : Prop :=
  Opening (fun k => present a b (i+k)) (fun k => d (i+k)) K (fun k => K (n (i+k)))


theorem phaseOpening.common (op : phaseOpening a b n d i)
    (r : Row a b n d) (small : ∀ j, i ≤ j → ∀ k, cost n j k ≤ B) :
    ∃ N : ℕ, ∀ (p : ℤ) (y : ℕ), Odd y → ShortcutOddOffset a y p →
      ∃ J : ℕ, ∀ k : ℕ, J ≤ k → syracuseExponent (syracuse^[k] y) ≤ N := by
  obtain ⟨k,z,h,vz,Q,adm,valid⟩ := op
  have half : ∀ j, i+k ≤ j → ∃ t : ℤ, 2*((Q (j-i):ℝ)/2)=t :=
    fun j _ => ⟨_,by ring⟩
  have below : ∀ j, i+k ≤ j → (Q (j-i):ℝ)/2 ≤ K (n j) := by
    intro j hj
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
    rw [Nat.add_sub_cancel_left]
    linarith only [(valid l (by omega)).1]
  have growth : ∀ j, i+k ≤ j → 3*((Q (j-i):ℝ)/2) ≤ 2^d j*((Q (j+1-i):ℝ)/2) := by
    intro j hj
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
    rw [Nat.add_sub_cancel_left,Nat.add_assoc,Nat.add_sub_cancel_left]
    have s : 3*(Q l:ℝ) ≤ 2^d (i+l)*(Q (l+1):ℝ) := by exact_mod_cast (valid l (by omega)).2
    linarith only [s]
  have start : (z:ℝ) < 2^h*((Q (i+k-i):ℝ)/2) := by
    rw [Nat.add_sub_cancel_left]
    have ha : 2*(z:ℝ) < 2^h*(Q k:ℝ) := by exact_mod_cast adm
    linarith only [ha]
  obtain ⟨N,_,all⟩ := common_gaps r (i:=i+k) (B:=B) (h:=h)
    (fun j hj => small j (by omega)) (fun j => (Q (j-i):ℝ)/2)
    half below growth vz.1.1 vz.1.2 vz.2 start
  exact ⟨N,all⟩

/-- The bounded-cost branch has an exact opening test over a fixed alphabet
of twenty signed letters, with one counter in the interval [0,2B].
The input depends on true phase membership. -/
theorem unit_test (r : Row a b n d)
    (small : ∀ j, i ≤ j → ∀ k, cost n j k ≤ B) {H t : ℕ}
    (fee : (B:ℝ)*(1/(2:ℝ)^H + (1-1/(3*(B:ℝ)))^t) ≤ 1) :
    ∃ L : ℕ → ℤ,
      (∀ j, Threshold (fun k => present a b (i+k)) K (fun k => K (n (i+k))) j (L j) ∧
        ∃ z h, Visit (fun k => present a b (i+k)) K (fun k => K (n (i+k))) j z h ∧
          z%3 ≠ 0 ∧ h ≤ H+3*t ∧ L j = 2*(z:ℤ)/2^h+1) ∧
      (let D := fun j => d (i+j)
       let c := code D L
       (∀ j, (1 ≤ D j ∧ D j ≤ 3) ∧ 1-(2:ℤ)^D j ≤ c j ∧ c j ≤ 2) ∧
       (∀ j, 0 ≤ dial D c (2*B) j ∧ dial D c (2*B) j ≤ 2*B) ∧
       (resets D c (2*B) ↔ ¬ phaseOpening a b n d i) ∧
       (¬resets D c (2*B) → ∃ N : ℕ, ∀ (p : ℤ) (y : ℕ), Odd y →
         ShortcutOddOffset a y p → ∃ J : ℕ, ∀ k : ℕ, J ≤ k →
           syracuseExponent (syracuse^[k] y) ≤ N)) := by
  obtain ⟨F,w⟩ := world_tail r i small
  choose L hL using w.low_threshold fee
  have letter (j : ℕ) := w.letter_range (hL j).1 (hL (j+1)).1
  have test := w.reset_test (L:=L) (fun j => (hL j).1)
  refine ⟨L,hL,fun j => ⟨⟨w.lo j,w.hi j⟩, letter j⟩,
    dial_bound _ _ _ (by positivity) (fun j => (letter j).1),test,?_⟩
  intro h
  have op : phaseOpening a b n d i := by_contra fun no => h (test.mpr no)
  exact op.common r small

end CollatzConjecture.HalfRise

#print axioms CollatzConjecture.HalfRise.counter_test
#print axioms CollatzConjecture.HalfRise.counter_escape
#print axioms CollatzConjecture.HalfRise.World.cut
#print axioms CollatzConjecture.HalfRise.World.reset_test
#print axioms CollatzConjecture.HalfRise.unit_test
