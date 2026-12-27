import Collatz.Ledger.HLPhaseBudget
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Logic.Function.Iterate

/-!
# A finite exact test against every inverse branch through a given depth

Let Y be the terminal of L odd steps from x, with a proposed clock L+b.
Under Test the complete tree down to L+P beats the integer or price
precisely when dividing x+1 by a nontrivial power of two and subtracting
one gives an odd companion meeting at L. Exponents in the tree are
unrestricted. The hypotheses impose an explicit bound on the segment and
a congruence at x. There is no claim that every escape has a winning branch.
-/

namespace CollatzConjecture.InverseTree

/-- Reverse depth, clock excess over the depth, and the odd predecessor. -/
inductive Back (Y : ℕ) : ℕ → ℕ → ℕ → Prop where
  | base (odd : Y%2=1) : Back Y 0 0 Y
  | lift {j s u b v : ℕ} (prev : Back Y j s u) (odd : v%2=1)
      (eqn : 3*v+1=2^(b+1)*u) : Back Y (j+1) (s+b) v

variable {Y j s u : ℕ}

theorem Back.odd (p : Back Y j s u) : u%2=1 := by
  cases p with
  | base o => exact o
  | lift _ o _ => exact o

end CollatzConjecture.InverseTree

namespace CollatzConjecture.InverseTree

open Function

theorem Back.split {Y L h t v : ℕ} (p : Back Y (L+h) t v) :
    ∃ u s b, Back Y L s u ∧ Back u h b v ∧ t=s+b := by
  induction h generalizing t v with
  | zero => exact ⟨v,t,0,p,.base p.odd,rfl⟩
  | succ h ih =>
    cases p with
    | @lift _ s u b v prev odd eqn =>
      obtain ⟨z,q,a,first,last,add⟩ := ih prev
      exact ⟨z,q,a+b,first,.lift last odd eqn,by omega⟩

private theorem ones {Y j s u : ℕ} (p : Back Y j s u) (r k : ℕ)
    (scale : u+1=3^r*k) : ∃ z, Back Y (j+r) s z ∧ z+1=2^r*k := by
  have kp : 0 < k := by
    by_contra! e
    simp [show k=0 by omega] at scale
  induction r generalizing k with
  | zero => exact ⟨u,p,by simpa using scale⟩
  | succ r ih =>
    have initial : u+1=3^r*(3*k) := by rw [scale,pow_succ,Nat.mul_assoc]
    obtain ⟨w, path, endval⟩ := ih (3*k) initial (by omega)
    let m := 2^r*k
    have mp : 0 < m := Nat.mul_pos (Nat.two_pow_pos _) kp
    have hv : w+1=3*m := by dsimp [m]; rw [endval]; ring
    have lift : Back Y ((j+r)+1) (s+0) (2*m-1) :=
      .lift (b:=0) path (by omega) (by change 3*(2*m-1)+1=2*w; omega)
    refine ⟨2*m-1,lift,?_⟩
    rw [pow_succ',Nat.mul_assoc]
    change 2*m-1+1=2*m
    omega

theorem Back.pad {Y j s u r d x : ℕ} (p : Back Y j s u)
    (eq : 2^(r+d)*(u+1)=3^r*(x+1)) :
    ∃ z, Back Y (j+r) s z ∧ 2^d*(z+1)=x+1 := by
  have cp := ((show Nat.Coprime 3 2 by decide).pow_left r).pow_right (r+d)
  obtain ⟨k, hk⟩ : 3^r ∣ u+1 := cp.dvd_of_dvd_mul_left ⟨x+1,eq⟩
  obtain ⟨z,path,zval⟩ := ones p r k hk
  refine ⟨z,path,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (a:=3) (by decide)) (n:=3^r)
  calc
    3^r*(2^d*(z+1)) = 2^(r+d)*(3^r*k) := by rw [zval,pow_add]; ring
    _ = 3^r*(x+1) := by rw [←hk,eq]

private theorem exponent_le {a b x y : ℕ} (xo : x%2=1) (eq : 2^a*x=2^b*y) : b ≤ a := by
  by_contra! h
  have div : 2^(a+1) ∣ 2^a*x := by
    rw [eq]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h) _
  rw [pow_succ] at div
  have even := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) div
  omega

/-- Each certified reverse path gives a genuine forward iterate of the odd map. -/
theorem Back.realize {Y j s u : ℕ} (p : Back Y j s u) (S E : ℕ → ℕ)
    (next : ∀ x, x%2=1 → (S x)%2=1) (step : ∀ x, x%2=1 → 2^E x*S x=3*x+1) :
    S^[j] u=Y := by
  induction p with
  | base _ => rfl
  | @lift j s u b v prev odd eqn ih =>
    have value := (step v odd).trans eqn
    have same := Nat.le_antisymm (exponent_le prev.odd value.symm) (exponent_le (next v odd) value)
    rw [same] at value
    have succ := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) value
    rw [iterate_succ_apply,succ,ih]


end CollatzConjecture.InverseTree

namespace CollatzConjecture.InverseTree

variable {Y w h s v : ℕ}

/-- The same reverse clock lifts over a change of seed by a multiple of
three to the power of its depth, provided both seeds are odd. -/
private theorem lower_seed (p : Back Y h s v) (wo : w%2=1)
    (a : ℕ) (eq : Y=w+3^h*a) :
    ∃ z, Back w h s z ∧ v=z+2^(h+s)*a := by
  induction p generalizing a with
  | base odd => exact ⟨w, Back.base wo, by simpa using eq⟩
  | @lift j s u b v prev vo step ih =>
    rw [pow_succ, mul_assoc] at eq
    obtain ⟨z, pz, hu⟩ := ih (3*a) eq
    let k := 2^(j+1+(s+b))*a
    have ke : k = 2*(2^(j+(s+b))*a) := by
      unfold k
      rw [show j+1+(s+b) = j+(s+b)+1 by omega, pow_succ', mul_assoc]
    have val : 3*v+1=2^(b+1)*z+3*k := by
      rw [step, hu]
      unfold k
      simp only [pow_add]
      ring
    have zo := pz.odd
    have hp : 0 < 2^(b+1)*z := Nat.mul_pos (by positivity) (by omega)
    have vk : k ≤ v := by omega
    have newval : 3*(v-k)+1 = 2^(b+1)*z := by omega
    exact ⟨v-k, Back.lift pz (by omega) newval, (Nat.sub_add_cancel vk).symm⟩

private theorem shifted_bound (p : Back w h s v) :
    3^h*(v+1) ≤ 2^(h+s)*(w+1) := by
  induction p with
  | base odd => simp
  | @lift j s u b v prev vo step ih =>
    have he : 2 ≤ 2^(b+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ b+1 by omega)
    have hs : 3*(v+1) ≤ 2^(b+1)*(u+1) := by rw [mul_add (2^(b+1)), mul_one]; omega
    calc
      3^(j+1)*(v+1) = 3^j*(3*(v+1)) := by rw [pow_succ, mul_assoc]
      _ ≤ 3^j*(2^(b+1)*(u+1)) := Nat.mul_le_mul_left _ hs
      _ = 2^(b+1)*(3^j*(u+1)) := by rw [mul_left_comm]
      _ ≤ 2^(b+1)*(2^(j+s)*(w+1)) := Nat.mul_le_mul_left _ ih
      _ = 2^(j+1+(s+b))*(w+1) := by
        rw [← mul_assoc, ← pow_add, show b+1+(j+s)=j+1+(s+b) by omega]

private theorem seed_one (p : Back w h s v) (eq : v = 1) : w = 1 := by
  induction p with
  | base odd => exact eq
  | @lift j s u b v prev vo step ih =>
    have pos : 0 < 2^b := by positivity
    have ho := prev.odd
    rw [eq, pow_succ', mul_assoc] at step
    have hu : u ≤ 2^b*u := Nat.le_mul_of_pos_left _ pos
    exact ih (by omega)

/-- Compare all inverse paths with the same path above an odd virtual
seed. The virtual path bounds the real clock and then the ancestor. -/
theorem virtual {x P d w h s v : ℕ} (xp : 1 ≤ x) (div : 3^P ∣ x-1)
    (hp : h ≤ P) (lo : 2^d ≤ w) (hi : w+1 ≤ 4*2^d) (wo : w%2=1)
    (p : Back (2^d*(x-1)+w) h s v) : x ≤ v ∧ 3^h ≤ 2^(h+s+d) := by
  obtain ⟨a, ha⟩ := (pow_dvd_pow 3 hp).trans div
  have eq : 2^d*(x-1)+w = w+3^h*(2^d*a) := by rw [ha]; ring
  obtain ⟨z, pz, hz⟩ := lower_seed p wo (2^d*a) eq
  have zo := pz.odd
  have price : 3^h ≤ 2^(h+s+d) := by
    have q := shifted_bound pz
    rw [pow_add 2 (h+s) d]
    by_cases one : z=1
    · have hw := seed_one pz one
      have hd : 2^d=1 := by
        have : 0 < 2^d := by positivity
        omega
      rw [one, hw] at q
      rw [hd, mul_one]
      omega
    · have left := Nat.mul_le_mul_left (3^h) (show 4 ≤ z+1 by omega)
      have right := Nat.mul_le_mul_left (2^(h+s)) hi
      have h3 : 3^h*4 ≤ 2^(h+s)*2^d*4 := by
        rw [mul_assoc, mul_comm (2^d) 4]
        exact left.trans (q.trans right)
      exact Nat.le_of_mul_le_mul_right h3 (by decide)
  refine ⟨?_, price⟩
  rw [← mul_assoc, ← pow_add] at hz
  have bound := Nat.mul_le_mul_right a price
  omega

end CollatzConjecture.InverseTree

namespace CollatzConjecture.InverseTree

structure Window (Y L b n x : ℕ) (C : ℕ → ℝ) : Prop where
  len : n ≤ L
  rate : ∀ j, j < L → 3*C (j+1) = 2*C j
  last : 2^b*C L = (x:ℝ)+1
  even : ∀ j, n ≤ j → j ≤ L → ∃ w : ℕ, C j = 2*(w:ℝ)
  fee : 2^b * (5/6:ℝ)^(L-n) ≤ 1
  err : 2^b * (5/6:ℝ)^(L-n) * |C 0-(Y:ℝ)| ≤ 1

variable {Y L b n x j s u : ℕ} {C : ℕ → ℝ}

theorem Window.shape (w : Window Y L b n x C) (j : ℕ) (le : j ≤ L) :
    2^b*C j = (3/2:ℝ)^(L-j)*((x:ℝ)+1) := by
  induction le using Nat.decreasingInduction with
  | self => simpa using w.last
  | of_succ i h ih =>
    rw [show L-i=L-(i+1)+1 by omega,pow_succ]
    linarith only [ih,congrArg (fun z => (2:ℝ)^b*z) (w.rate i h)]

theorem Window.trichotomy (w : Window Y L b n x C) (p : Back Y j s u)
    (lo : n ≤ j) (hi : j ≤ L) :
    let t := 2^s*C j-(u:ℝ)
    t ≤ -1 ∨ t=1 ∨ 2 ≤ t := by
  obtain ⟨z,hz⟩ := w.even j lo hi
  have h := p.odd
  dsimp only
  rw [hz, mul_left_comm, show (2:ℝ)^s*(z:ℝ)=((2^s*z:ℕ):ℝ) by push_cast;rfl]
  rcases (show 2*(2^s*z)+1 ≤ u ∨ 2*(2^s*z)=u+1 ∨ u+2 ≤ 2*(2^s*z) by omega) with h|h|h
  · left
    have he : 2*(((2^s*z):ℕ):ℝ)+1 ≤ (u:ℝ) := by exact_mod_cast h
    linarith only [he]
  · right;left
    have he : 2*(((2^s*z):ℕ):ℝ) = (u:ℝ)+1 := by exact_mod_cast h
    linarith only [he]
  right; right
  have he : (u:ℝ)+2 ≤ 2*(((2^s*z):ℕ):ℝ) := by exact_mod_cast h
  linarith only [he]

theorem shrink {t t' : ℝ} {a : ℕ} (r : 3*t'=2^(a+1)*t+1)
    (tr : t ≤ -1 ∨ 2 ≤ t) :
    |t'| ≤ 2^a*(5/6)*|t| := by
  rw [pow_succ] at r
  have ge : (1:ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
  rcases tr with l|h
  · have hh := mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ 2^a by positivity)
    rw [abs_of_nonpos (show t'≤0 by linarith),abs_of_nonpos (by linarith : t ≤ 0)]
    linarith
  have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^a by positivity)
  rw [abs_of_nonneg (show 0 ≤ t' by linarith),abs_of_nonneg (by linarith : 0 ≤ t)]
  linarith

end CollatzConjecture.InverseTree

namespace CollatzConjecture.InverseTree

variable {Y L b n x j s u : ℕ} {C : ℕ → ℝ}

def Candidate (Y L x : ℕ) : Prop :=
  ∃ d z a : ℕ, 0 < d ∧ 2^d*(z+1)=x+1 ∧ Back Y L a z

theorem Window.hit (w : Window Y L b n x C) (no : ¬ Candidate Y L x)
    (p : Back Y j s u) (jl : j ≤ L) (eq : 2^s*C j-(u:ℝ)=1) : b ≤ s := by
  by_contra! lt
  have h : 2^((L-j)+(b-s)) * (u+1)=3^(L-j)*(x+1) := by
    suffices (2:ℝ)^((L-j)+(b-s))*((u:ℝ)+1) = 3^(L-j)*((x:ℝ)+1) by exact_mod_cast this
    have hs : (2:ℝ)^s*C j = (u:ℝ)+1 := by linarith only [eq]
    have hv := w.shape j jl
    rw [div_pow,div_mul_eq_mul_div] at hv
    have hh := (eq_div_iff (by positivity)).mp hv
    rw [←hs,pow_add,←mul_assoc, mul_assoc _ _ ((2:ℝ)^s), ←pow_add,
        Nat.sub_add_cancel lt.le]
    linarith only [hh]
  obtain ⟨z,path,price⟩ := p.pad h
  rw [Nat.add_sub_of_le jl] at path
  exact no ⟨b-s,z,s,by omega,price,path⟩

private theorem gentle {t t' z : ℝ} {a s : ℕ} (r : 3*t'=2^(a+1)*t+1)
    (zp : 0 ≤ z) (small : z ≤ 1) (cost : z*|t| ≤ 2^s) :
    z*|t'| ≤ 2^(s+a) := by
  rw [pow_succ] at r
  have ge : (1:ℝ) ≤ 2^(s+a) := one_le_pow₀ (by norm_num)
  rw [pow_add] at ge ⊢
  rw [← abs_of_nonneg zp,←abs_mul]
  apply abs_le.mpr
  have a1 := mul_le_mul_of_nonneg_left ((abs_le.mp (show |z*t| ≤ 2^s by
    rw [abs_mul,abs_of_nonneg zp]; exact cost)).1) (show (0:ℝ) ≤ 2^a by positivity)
  have a2 := mul_le_mul_of_nonneg_left ((abs_le.mp (show |z*t| ≤ 2^s by
    rw [abs_mul,abs_of_nonneg zp]; exact cost)).2) (show (0:ℝ) ≤ 2^a by positivity)
  constructor <;> linarith only [a1,a2,ge,small,zp,congrArg (fun w => z*w) r]

theorem Window.contract (w : Window Y L b n x C) (no : ¬ Candidate Y L x)
    (p : Back Y j s u) (jl : j ≤ L) :
    2^b*(5/6:ℝ)^(L-max j n)*|2^s*C j-(u:ℝ)| ≤ 2^s := by
  induction p with
  | base odd => simpa using w.err
  | @lift j s u a v prev odd eqn ih =>
    let t := 2^s*C j-(u:ℝ)
    let t' := 2^(s+a)*C (j+1)-(v:ℝ)
    have r : 3*t'=2^(a+1)*t+1 := by
      have hv : 3*(v:ℝ)+1=2^(a+1)*(u:ℝ) := by exact_mod_cast eqn
      unfold t t'
      rw [pow_add,pow_succ]
      rw [pow_succ] at hv
      linarith only [hv,congrArg (fun z => (2:ℝ)^s*2^a*z) (w.rate j jl)]
    specialize ih (by omega)
    by_cases early : j < n
    · rw [max_eq_right early]
      rw [max_eq_right early.le] at ih
      exact gentle r (by positivity) w.fee ih
    have nj : n ≤ j := by omega
    rw [max_eq_left (by omega : n ≤ j+1)]
    rw [max_eq_left nj,show L-j=L-(j+1)+1 by omega,pow_succ] at ih
    let z := 2^b*(5/6:ℝ)^(L-(j+1))
    have zp : 0 ≤ z := by unfold z;positivity
    have tr := w.trichotomy prev nj (by omega)
    by_cases eq : t=1
    · have cap : z ≤ 2^s := by
        apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (w.hit no prev (by omega) eq))
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      have tsmall : |t'| ≤ (2:ℝ)^a := by
        have ge : (1:ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
        rw [pow_succ,eq] at r
        exact abs_le.mpr ⟨by linarith only [r,ge],by linarith only [r,ge]⟩
      change z*|t'| ≤ 2^(s+a)
      rw [pow_add]
      exact mul_le_mul cap tsmall (abs_nonneg _) (by positivity)
    have small := shrink r (tr.imp_right (fun h => h.resolve_left eq))
    have m := mul_le_mul_of_nonneg_left small zp
    have q := mul_le_mul_of_nonneg_left ih (show (0:ℝ) ≤ 2^a by positivity)
    change z*|t'| ≤ 2^(s+a)
    rw [pow_add]
    unfold z t t' at *
    linarith only [m,q]

end CollatzConjecture.InverseTree

namespace CollatzConjecture.InverseTree

variable {Y L b n x j s u : ℕ} {C : ℕ → ℝ}

private theorem unscale {e b s r : ℕ} {t : ℝ} (er : e ≤ r) (tp : 0 ≤ t)
    (h : 2^b*(5/6:ℝ)^e*t ≤ 2^s) :
    2^b*t ≤ 2^s*(3/2:ℝ)^r := by
  have h1 : (2/3:ℝ)^r ≤ (5/6:ℝ)^e :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) er).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
    (by positivity : (0:ℝ) ≤ 2^b)) tp
  have g := mul_le_mul_of_nonneg_right (v.trans h) (show (0:ℝ) ≤ (3/2)^r by positivity)
  have co : (2/3:ℝ)^r * (3/2:ℝ)^r = 1 := by rw [←mul_pow];norm_num
  linarith only [g,congrArg (fun z => (2:ℝ)^b*t*z) co]

theorem Window.estimate (w : Window Y L b n x C) (no : ¬ Candidate Y L x)
    (p : Back Y j s u) (jl : j ≤ L) :
    (2:ℝ)^b ≤ 2^s*(3/2:ℝ)^(L-j) ∧
    2^s*(3/2:ℝ)^(L-j)*x ≤ 2^b*(u:ℝ) ∧
    2^b*(u:ℝ) ≤ 2^s*(3/2:ℝ)^(L-j)*((x:ℝ)+2) := by
  have co := w.contract no p jl
  have charge : (2:ℝ)^b*(5/6:ℝ)^(L-max j n)*1 ≤ 2^s := by
    by_cases e : j < n
    · rw [max_eq_right e.le,mul_one]
      exact w.fee.trans (one_le_pow₀ (by norm_num))
    have tr := w.trichotomy p (by omega) jl
    apply le_trans _ co
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases tr with lt|eq|gt
    · exact (show 1 ≤ -((2:ℝ)^s*C j-u) by linarith).trans (neg_le_abs _)
    · rw [eq,abs_one]
    exact (show 1 ≤ (2:ℝ)^s*C j-u by linarith).trans (le_abs_self _)
  have le : L-max j n ≤ L-j := Nat.sub_le_sub_left (le_max_left _ _) _
  have fee := unscale le (by norm_num) charge
  rw [mul_one] at fee
  have h := unscale le (abs_nonneg _) co
  have hh := congrArg (fun z => (2:ℝ)^s*z) (w.shape _ jl)
  rw [←abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^b),←abs_mul] at h
  refine ⟨fee,?_⟩
  constructor <;> linarith only [hh,(abs_le.mp h).1,(abs_le.mp h).2]

theorem Window.before (w : Window Y L b n x C) (no : ¬ Candidate Y L x)
    (p : Back Y j s u) (jl : j ≤ L) :
    x ≤ u ∧ 2^(L+b)*3^j ≤ 2^(j+s)*3^L := by
  obtain ⟨price,low,_⟩ := w.estimate no p jl
  constructor
  · have m := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg (α:=ℝ) x)
    exact_mod_cast le_of_mul_le_mul_left (m.trans low) (by positivity : (0:ℝ) < 2^b)
  rw [div_pow,←mul_div_assoc] at price
  have h := (le_div_iff₀ (by positivity)).mp price
  have hi : (2:ℕ)^b*2^(L-j) ≤ 2^s*3^(L-j) := by exact_mod_cast h
  have scaled := Nat.mul_le_mul_left (2^j*3^j) hi
  conv_lhs => rw [show L+b=j+(L-j)+b by omega,pow_add,pow_add]
  conv_rhs => rw [pow_add,show L=j+(L-j) by omega,pow_add]
  linarith only [scaled]

theorem Window.final_bound (w : Window Y L b n x C) (no : ¬ Candidate Y L x)
    (xo : x%2=1) (p : Back Y L s u) :
    ∃ d v, s=b+d ∧ u=2^d*(x-1)+v ∧ 2^d ≤ v ∧ v+1 ≤ 4*2^d ∧ v%2=1 := by
  obtain ⟨price,low,hi⟩ := w.estimate no p le_rfl
  simp only [Nat.sub_self,pow_zero,mul_one] at price low hi
  have bs := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp price
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le bs
  rw [pow_add,mul_assoc] at low
  rw [pow_add,mul_assoc _ _ ((x:ℝ)+2)] at hi
  have lo : 2^d*x ≤ u := by
    exact_mod_cast (le_of_mul_le_mul_left low (by positivity : (0:ℝ) < 2^b))
  have up : u ≤ 2^d*(x+2) := by
    exact_mod_cast (le_of_mul_le_mul_left hi (by positivity : (0:ℝ) < 2^b))
  have e : 2^d*x=2^d*(x-1)+2^d := by rw [←Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ x)]
  have even : 2^d*(x-1)%2=0 := by
    rw [Nat.mul_mod,show (x-1)%2=0 by omega];simp
  have o := p.odd
  have dp := Nat.two_pow_pos d
  rw [Nat.mul_add] at up
  exact ⟨d,u-2^d*(x-1),rfl,by omega,by omega,by omega,by omega⟩

end CollatzConjecture.InverseTree

namespace CollatzConjecture.InverseTree
open Function

variable {Y L b n x j s u P r : ℕ} {C : ℕ → ℝ}

theorem Window.all_depths (w : Window Y L b n x C) (no : ¬ Candidate Y L x)
    (xo : x%2=1) (div : 3^P ∣ x-1) (p : Back Y j s u) (jl : j ≤ L+P) :
    x ≤ u ∧ 2^(L+b)*3^j ≤ 2^(j+s)*3^L := by
  by_cases early : j ≤ L
  · exact w.before no p early
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le (show L ≤ j by omega)
  obtain ⟨y,c,a,left,right,eq⟩ := p.split
  obtain ⟨d,v,price,rep,lo,hi,odd⟩ := w.final_bound no xo left
  rw [rep] at right
  obtain ⟨value,clock⟩ := virtual (by omega) div (by omega) lo hi odd right
  refine ⟨value,?_⟩
  rw [pow_add 3 L h, show L+h+s=L+b+(h+a+d) by omega,pow_add 2 (L+b)]
  have m := Nat.mul_le_mul_left (2^(L+b)*3^L) clock
  linarith only [m]

/-- A checkable window for a start whose successor in the usual integer
ordering is divisible by a large power of two. -/
structure Test (Y L b r x : ℕ) : Prop where
  len : r ≤ L
  block : 2^(b+r+1) ∣ x+1
  fee : 2^b * (5/6:ℝ)^r ≤ 1
  err : (5/6:ℝ)^r * |(3/2:ℝ)^L*((x:ℝ)+1)-2^b*Y| ≤ 1

theorem Test.window (a : Test Y L b r x) : ∃ C, Window Y L b (L-r) x C := by
  let C := fun j => (3/2:ℝ)^(L-j)*((x:ℝ)+1)/2^b
  have net (j : ℕ) : (2:ℝ)^b*C j=(3/2:ℝ)^(L-j)*((x:ℝ)+1) :=
    mul_div_cancel₀ _ (by positivity)
  have lr : L-(L-r)=r := by have := a.len;omega
  refine ⟨C,Nat.sub_le _ _,?_,by simpa using net L,?_,by rw [lr];exact a.fee,?_⟩
  · intro j jl
    unfold C
    rw [show L-j=L-(j+1)+1 by omega,pow_succ]
    ring
  · intro j nj jl
    have dv : 2^(L-j+1+b) ∣ x+1 := (pow_dvd_pow 2 (by omega)).trans a.block
    obtain ⟨z,hz⟩ := dv
    refine ⟨3^(L-j)*z,?_⟩
    have price : (x:ℝ)+1 = 2^(L-j+1+b)*(z:ℝ) := by exact_mod_cast hz
    apply mul_left_cancel₀ (by positivity : (2:ℝ)^b ≠ 0)
    rw [net, price, div_pow, pow_add 2 (L-j+1),pow_succ]
    push_cast
    field_simp
  rw [lr,mul_comm ((2:ℝ)^b),mul_assoc,←abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^b),←abs_mul,
    mul_sub,net,Nat.sub_zero]
  exact a.err

theorem Test.obstruction (a : Test Y L b r x)
    (xo : x%2=1) (div : 3^P ∣ x-1) :
    (∃ j s u, j ≤ L+P ∧ Back Y j s u ∧
      (u < x ∨ 2^(j+s)*3^L < 2^(L+b)*3^j)) ↔ Candidate Y L x := by
  obtain ⟨C,w⟩ := a.window
  constructor
  · rintro ⟨j,s,u,jl,p,beat⟩
    by_contra no
    obtain ⟨v,c⟩ := w.all_depths no xo div p jl
    omega
  rintro ⟨d,z,s,dp,eq,p⟩
  have twice := Nat.mul_le_mul_right (z+1) (show 2 ≤ 2^d from
    Nat.pow_le_pow_right (by decide : 0 < 2) dp)
  exact ⟨L,s,z,by omega,p,Or.inl (by omega)⟩

end CollatzConjecture.InverseTree

namespace CollatzConjecture.InverseTree
open Function

variable {S E : ℕ → ℕ} {Y L b n x P r : ℕ}

theorem trace (S E : ℕ → ℕ) (next : ∀ u, u%2=1 → (S u)%2=1)
    (step : ∀ u, u%2=1 → 2^E u*S u=3*u+1) {z : ℕ} (zo : z%2=1) (j : ℕ) :
    ∃ s, Back (S^[j] z) j s z := by
  induction j generalizing z with
  | zero => exact ⟨0,.base zo⟩
  | succ j ih =>
    obtain ⟨s,p⟩ := ih (next z zo)
    have ge : 0 < E z := by
      by_contra! h
      have eq := step z zo
      rw [show E z=0 by omega,pow_zero,one_mul] at eq
      have := next z zo
      omega
    rw [iterate_succ_apply]
    exact ⟨s+(E z-1),.lift p zo (by rw [Nat.sub_add_cancel ge,step z zo])⟩

/-- Against the complete inverse tree, only the rays obtained by dividing
x+1 by powers of two and subtracting one need to be checked. -/
theorem Test.finite (a : Test Y L b r x)
    (S E : ℕ → ℕ) (next : ∀ u, u%2=1 → (S u)%2=1)
    (step : ∀ u, u%2=1 → 2^E u*S u=3*u+1)
    (xo : x%2=1) (div : 3^P ∣ x-1) :
    (∃ j ≤ L+P, ∃ z < x, z%2=1 ∧ S^[j] z=Y) ↔
    ∃ d z : ℕ, 0 < d ∧ 2^d*(z+1)=x+1 ∧ z%2=1 ∧ S^[L] z=Y := by
  constructor
  · rintro ⟨j,jl,z,zx,zo,hit⟩
    obtain ⟨s,p⟩ := trace S E next step zo j
    rw [hit] at p
    obtain ⟨d,w,c,dp,eq,path⟩ := (a.obstruction xo div).mp ⟨j,s,z,jl,p,Or.inl zx⟩
    exact ⟨d,w,dp,eq,path.odd,path.realize S E next step⟩
  rintro ⟨d,z,dp,eq,zo,meet⟩
  have h := Nat.mul_le_mul_right (z+1) (show 2 ≤ 2^d from Nat.pow_le_pow_right (by decide : 0 < 2) dp)
  exact ⟨L,by omega,z,by omega,zo,meet⟩

end CollatzConjecture.InverseTree

namespace CollatzConjecture.InverseTree
open Function Erdos1135.Tao

variable {L b r x P : ℕ}

/-- A single finite list at one depth suffices even though no bound is
imposed on the exponents of the other inverse paths. -/
theorem Test.syracuse_iff (a : Test (syracuse^[L] x) L b r x)
    (xo : Odd x) (div : 3^P ∣ x-1) :
    (∃ j ≤ L+P, ∃ z < x, Odd z ∧ syracuse^[j] z=syracuse^[L] x) ↔
    ∃ d z : ℕ, 0 < d ∧ 2^d*(z+1)=x+1 ∧ Odd z ∧ syracuse^[L] z=syracuse^[L] x := by
  simpa only [Nat.odd_iff] using a.finite syracuse syracuseExponent
    (fun u _ => Nat.odd_iff.mp (syracuse_odd u))
    (fun u _ => two_pow_syracuseExponent_mul_syracuse u) (Nat.odd_iff.mp xo) div

private theorem escape_iff {z : ℕ} (zo : Odd z) (j : ℕ) :
    HasUnboundedOrbit (syracuse^[j] z) ↔ HasUnboundedOrbit z := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply,ih (syracuse_odd z),hasUnboundedOrbit_syracuse_iff_of_odd zo]

/-- If any branch beats the prescribed price through the stated depth,
one of the listed smaller odd starts inherits escape. -/
theorem Test.smaller_escape (a : Test (syracuse^[L] x) L b r x)
    (xo : Odd x) (div : 3^P ∣ x-1) (unb : HasUnboundedOrbit x)
    {j s u : ℕ} (jl : j ≤ L+P) (path : Back (syracuse^[L] x) j s u)
    (beat : u < x ∨ 2^(j+s)*3^L < 2^(L+b)*3^j) :
    ∃ z : ℕ, 0 < z ∧ z < x ∧ Odd z ∧ HasUnboundedOrbit z ∧
      (∃ d : ℕ, 0 < d ∧ 2^d*(z+1)=x+1) ∧ syracuse^[L] z=syracuse^[L] x := by
  obtain ⟨d,z,c,dp,eq,p⟩ := (a.obstruction (Nat.odd_iff.mp xo) div).mp ⟨j,s,u,jl,path,beat⟩
  have zo : Odd z := Nat.odd_iff.mpr p.odd
  have h := Nat.mul_le_mul_right (z+1) (show 2 ≤ 2^d from Nat.pow_le_pow_right (by decide : 0 < 2) dp)
  have hit := p.realize syracuse syracuseExponent
    (fun u _ => Nat.odd_iff.mp (syracuse_odd u))
    (fun u _ => two_pow_syracuseExponent_mul_syracuse u)
  refine ⟨z,zo.pos,by omega,zo,(escape_iff zo L).mp ?_,⟨d,dp,eq⟩,hit⟩
  rw [hit]
  exact (escape_iff xo L).mpr unb

#print axioms Test.obstruction
#print axioms Test.syracuse_iff
#print axioms Test.smaller_escape
end CollatzConjecture.InverseTree
