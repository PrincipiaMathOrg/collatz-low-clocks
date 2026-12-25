import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Realization of separated minimum-score phases

The phase digits belong to {1,2,3}, each 2 is followed by a 1 and each
3 by at least three 1s. A 3 requires the next minimum to be 7 modulo 9.
Then every selected minimum (using the actual successor on 1s) follows
the genuine odd orbit, and all digits are at most 2.

Envelope packages the input from MinimumScorePhases and score transport.
The reductions of the alphabet to 1..3 and of the residue after 3, and
the construction of this input from an escape, are hypotheses here.
No common choice of merger times is assumed. All actual forward visits
are aligned by the number of odd steps. The discount argument compares
scaled score defects, followed by a finite exact difference calculation.
-/
namespace CollatzConjecture.PhaseSpacing

structure State where
  h : ℕ
  a : ℤ
  deriving DecidableEq, Repr

def Valid (v : State) : Prop := (v.a + 2^v.h) % 2 = 1
instance (v : State) : Decidable (Valid v) := by unfold Valid; infer_instance

/-- Exact difference after cancelling the next phase minimum. -/
def Step (d : ℕ) (c : ℤ) (v : State) (e : ℕ) (w : State) : Prop :=
  0 < e ∧ e+w.h=v.h+d ∧ 2^e*w.a=2^v.h*(c-1)+3*v.a+1 ∧ Valid w

def root : State := ⟨0,0⟩

/-- An actual aligned visitor. -/
structure Path (d : ℕ → ℕ) (c : ℕ → ℤ) (v : ℕ → State) (e : ℕ → ℕ) : Prop where
  start : v 0 = root
  step : ∀ i, Step (d i) (c i) (v i) (e i) (v (i+1))

end CollatzConjecture.PhaseSpacing

namespace CollatzConjecture.PhaseSpacing

structure Orbit (d : ℕ → ℕ) (U : ℕ → ℝ) where
  z : ℕ → ℕ
  e : ℕ → ℕ
  h : ℕ → ℕ
  odd : ∀ i, z i % 2 = 1
  pos : ∀ i, 1 ≤ e i
  count : ∀ i, e i + h (i+1) = h i + d i
  value : ∀ i, 2^e i*z (i+1) = 3*z i + 1
  major : ∀ i, (z i : ℝ) ≤ 2^h i*U i
  limit : ∀ ε : ℝ, 0 < ε → ∀ b : ℕ, ∃ i ≥ b, 2^h i*U i - (z i : ℝ) < ε*(2^h i*U i)

def fee (x d : ℕ → ℕ) (i : ℕ) : ℤ := 3*(x i : ℤ)+1-2^d i*(x (i+1) : ℤ)

def Orbit.state {d : ℕ → ℕ} {U : ℕ → ℝ} (o : Orbit d U) (x : ℕ → ℕ) (i : ℕ) : State :=
  ⟨o.h i, (o.z i : ℤ)-2^o.h i*(x i : ℤ)⟩

structure Envelope (x d : ℕ → ℕ) (U : ℕ → ℝ) : Prop where
  odd : ∀ i, x i % 2 = 1
  unit : ∀ i, x i % 3 ≠ 0
  prev : ∀ i, d i ≠ 1 → x i % 3 = 2
  parent : ∀ i j, 1 ≤ j → j < d i → (2^j*x (i+1))%9 ∉ ([4,7] : List ℕ)
  lo : ∀ i, 1 ≤ d i
  hi : ∀ i, d i ≤ 4
  tight : ∀ i, d i = 1 → fee x d i = 0
  pos : ∀ i, 0 < U i
  rate : ∀ i, 2^d i*U (i+1) = 3*U i
  visit : ∀ i, ∃ o : Orbit (fun j => d (i+j)) (fun j => U (i+j)), o.z 0 = x i ∧ o.h 0 = 0

end CollatzConjecture.PhaseSpacing

namespace CollatzConjecture.PhaseSpacing

/-- An orbit initially synchronized with an odd integer sequence gives a
path of the exact signed differences. -/
theorem Orbit.path {d x : ℕ → ℕ} {U : ℕ → ℝ} (o : Orbit d U)
    (odd : ∀ i, x i % 2 = 1) (z : o.z 0 = x 0) (h : o.h 0 = 0) :
    Path d (fee x d) (o.state x) o.e := by
  constructor
  · simp [Orbit.state,root,z,h]
  · intro i
    refine ⟨o.pos i,o.count i,?_,?_⟩
    · have value : (2:ℤ)^o.e i*(o.z (i+1):ℤ)=3*(o.z i:ℤ)+1 := by exact_mod_cast o.value i
      have pow := congrArg (fun n : ℕ => (2:ℤ)^n) (o.count i)
      change (2:ℤ)^(o.e i+o.h (i+1))=2^(o.h i+d i) at pow
      rw [pow_add,pow_add] at pow
      dsimp [Orbit.state,fee]
      rw [mul_sub,value,←mul_assoc,pow]
      ring
    · have xo : ((x (i+1):ℕ):ℤ)%2=1 := by exact_mod_cast odd (i+1)
      have zo : ((o.z (i+1):ℕ):ℤ)%2=1 := by exact_mod_cast o.odd (i+1)
      let p := (2:ℤ)^o.h (i+1)
      change ((o.z (i+1):ℤ)-p*x (i+1)+p)%2=1
      rw [show (o.z (i+1):ℤ)-p*x (i+1)+p=o.z (i+1)+p*(1-x (i+1)) by ring,
        Int.add_emod,zo,Int.mul_emod,show (1-(x (i+1):ℤ))%2=0 by omega]
      simp

/-- Shift the orbit and its two clocks to the same tail of the envelope. -/
def Orbit.shift {d : ℕ → ℕ} {U : ℕ → ℝ} (o : Orbit d U) (b : ℕ) :
    Orbit (fun j => d (b+j)) (fun j => U (b+j)) where
  z i := o.z (b+i)
  e i := o.e (b+i)
  h i := o.h (b+i)
  odd i := o.odd (b+i)
  pos i := o.pos (b+i)
  count i := o.count (b+i)
  value i := o.value (b+i)
  major i := o.major (b+i)
  limit ε pos n := by
    obtain ⟨j,hj,close⟩ := o.limit ε pos (b+n)
    refine ⟨j-b,by omega,?_⟩
    rw [show b+(j-b)=j by omega]
    exact close

#print axioms Orbit.path
#print axioms Orbit.shift
end CollatzConjecture.PhaseSpacing

namespace CollatzConjecture.PhaseSpacing
noncomputable section

variable {d : ℕ → ℕ} {U : ℕ → ℝ}

/-- No positive orbit can have only single halvings forever. -/
private theorem no_single_tail (o : Orbit d U) (h : ∀ i, o.e i = 1) : False := by
  have hd (n i : ℕ) : 2^n ∣ o.z i + 1 := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      have hz := o.value i
      rw [h i, pow_one] at hz
      apply ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
      rw [show 3*(o.z i + 1) = 2*(o.z (i+1) + 1) by omega, pow_succ']
      exact mul_dvd_mul_left _ (ih (i+1))
  exact (Nat.not_le_of_gt Nat.lt_two_pow_self)
    (Nat.le_of_dvd (Nat.succ_pos _) (hd (o.z 0+1) 0))

private theorem strict_lower (o : Orbit d U) {D : ℕ → ℝ} (nn : ∀ i, 0 ≤ D i)
    (eq : ∀ i, 3*D i = 1 + 2^o.e i * D (i+1)) : 1 < D 0 := by
  have le (i : ℕ) : 2 * D (i+1) ≤ 3 * D i - 1 := by
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (o.pos i)
    rw [pow_one] at hp
    linarith only [eq i, mul_le_mul_of_nonneg_right hp (nn (i+1))]
  have lower (k : ℕ) : 1 ≤ D k := by
    by_contra! h
    have grow (i : ℕ) : (1 + (i:ℝ)/2) * (1-D k) ≤ 1-D (k+i) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.cast_succ, ← Nat.add_assoc]
        linarith only [ih, le (k+i), mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr h.le)]
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / (1 - D k))
    have hl := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
    linarith only [hl, grow n, nn (k+n), h]
  by_contra! hh
  have upper (i : ℕ) : D i ≤ 1 := by
    induction i with
    | zero => exact hh
    | succ i ih => linarith only [le i, ih]
  apply no_single_tail o
  intro i
  by_contra he
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 2 ≤ o.e i by have := o.pos i; omega)
  have hn := mul_le_mul_of_nonneg_right hp (nn (i+1))
  linarith only [upper i, eq i, lower (i+1), hn]

/-- Envelope following r forced unit digits, with free value b. -/
private def B (b : ℝ) : ℕ → ℝ
  | 0 => b
  | r+1 => (1 + 2 * B b r) / 3

private theorem B_one {b : ℝ} (hb : 1 ≤ b) (r : ℕ) : 1 ≤ B b r := by
  induction r with
  | zero => exact hb
  | succ r ih => rw [B]; linarith

private def Reset (d : ℕ → ℕ) (b : ℝ) : Prop :=
  ∀ i, d i ≠ 1 → ∃ s, (∀ j < s, d (i+1+j) = 1) ∧ 1 + 2^d i * B b s ≤ 3*b

private theorem next_B {b : ℝ} (hb : 1 ≤ b) (reset : Reset d b)
    (i r : ℕ) (h : ∀ j < r, d (i+j) = 1) :
    ∃ s, (∀ j < s, d (i+1+j) = 1) ∧ 1 + 2^d i * B b s ≤ 3 * B b r := by
  cases r with
  | succ r =>
    refine ⟨r, fun j hj => ?_, ?_⟩
    · rw [Nat.add_assoc, Nat.add_comm 1]
      exact h (j+1) (by omega)
    · have hd : d i = 1 := h 0 (Nat.succ_pos _)
      rw [hd, pow_one, B]
      linarith
  | zero =>
    by_cases hd : d i = 1
    · refine ⟨0, fun j hj => by omega, ?_⟩
      rw [hd, pow_one, B]
      linarith only [hb]
    · exact reset i hd

/-- Start the comparison after the initial digit to retain its exact contribution. -/
private theorem score (o : Orbit d U) {b : ℝ} (hb : 1 ≤ b) (reset : Reset d b)
    (unit : d 0 = 1) (r : ℕ) (forced : ∀ j < r, d (1+j) = 1)
    (pos : ∀ i, 0 < U i) (rate : ∀ i, 2^d i * U (i+1) = 3*U i) :
    1 < 2^(o.h 0)*U 0 - (o.z 0 : ℝ) ∧
    3*(2^(o.h 0)*U 0 - (o.z 0 : ℝ)) ≤ 1 + 2 * 2^o.h 0 * B b r := by
  let H (i : ℕ) := (2:ℝ)^o.h i
  let D (i : ℕ) := H i * U i - (o.z i : ℝ)
  have hp (i : ℕ) : 0 < H i := by unfold H; positivity
  have heights (i : ℕ) : 2^o.e i * H (i+1) = H i * 2^d i := by
    unfold H
    rw [← pow_add, o.count, pow_add]
  have recD (i : ℕ) : 3*D i = 1 + 2^o.e i * D (i+1) := by
    have hz : (2:ℝ)^o.e i * o.z (i+1) = 3*(o.z i : ℝ) + 1 := by
      exact_mod_cast o.value i
    unfold D
    rw [mul_sub ((2:ℝ)^o.e i), ← mul_assoc ((2:ℝ)^o.e i), heights,
      mul_assoc (H i), rate, hz]
    ring
  refine ⟨strict_lower o (fun i => sub_nonneg.mpr (o.major i)) recD, ?_⟩
  have ub : D 1 ≤ H 1 * B b r := by
    by_contra! ht
    let ε := (D 1 - H 1 * B b r) / (H 1 * U 1)
    have he : 0 < ε := div_pos (sub_pos.mpr ht) (mul_pos (hp 1) (pos 1))
    have grow (i : ℕ) (hi : 1 ≤ i) :
        ∃ s, (∀ j < s, d (i+j) = 1) ∧ H i * B b s + ε*(H i * U i) ≤ D i := by
      induction i, hi using Nat.le_induction with
      | base =>
        refine ⟨r, forced, ?_⟩
        dsimp [ε]
        rw [div_mul_cancel₀ _ (mul_pos (hp 1) (pos 1)).ne']
        linarith
      | succ i hi ih =>
        obtain ⟨s, hs, hl⟩ := ih
        obtain ⟨t, ht, hu⟩ := next_B hb reset i s hs
        refine ⟨t, ht, ?_⟩
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^o.e i by positivity)
        have ht' : (2:ℝ)^o.e i * (H (i+1) * U (i+1)) = H i * (3*U i) := by
          rw [← mul_assoc, heights, mul_assoc, rate]
        have hk : (1:ℝ) ≤ H i := one_le_pow₀ (by norm_num)
        rw [mul_add, ← mul_assoc, heights, mul_left_comm _ ε, ht']
        linarith only [hl, hk, recD i, mul_le_mul_of_nonneg_left hu (hp i).le]
    obtain ⟨i, hi, hs⟩ := o.limit ε he 1
    obtain ⟨s, _, hl⟩ := grow i hi
    change D i < ε * (H i * U i) at hs
    have hn := mul_nonneg (hp i).le (le_trans (by norm_num) (B_one hb s))
    linarith only [hs, hl, hn]
  have hh := mul_le_mul_of_nonneg_left ub (show (0:ℝ) ≤ 2^o.e 0 by positivity)
  have h0 : (2:ℝ)^o.e 0 * H 1 = H 0 * 2 := by simpa [unit] using heights 0
  rw [← mul_assoc, h0] at hh
  change 3 * D 0 ≤ 1 + 2 * H 0 * B b r
  linarith only [hh, recD 0]

theorem Orbit.three (o : Orbit d U) (hi : ∀ i, d i ≤ 3)
    (sp : ∀ i, d i ≠ 1 → d (i+1) = 1)
    (long : ∀ i, d i = 3 → ∀ j : ℕ, 1 ≤ j → j ≤ 3 → d (i+j) = 1)
    (first : ∀ i < 3, d i = 1) (pos : ∀ i, 0 < U i)
    (rate : ∀ i, 2^d i * U (i+1) = 3*U i) :
    1 < 2^(o.h 0)*U 0 - (o.z 0 : ℝ) ∧
    3*17*(2^(o.h 0)*U 0 - (o.z 0 : ℝ)) ≤ (3*65-17:ℝ)*2^(o.h 0) + 17 := by
  have reset : Reset d (179/17) := by
    intro i hd
    by_cases h3 : d i = 3
    · refine ⟨3, fun j hj => ?_, ?_⟩
      · rw [Nat.add_assoc]
        exact long i h3 (1+j) (by omega) (by omega)
      · norm_num [h3, B]
    · refine ⟨1, fun j hj => ?_, ?_⟩
      · rw [show j = 0 by omega, Nat.add_zero]
        exact sp i hd
      · have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
          (show d i ≤ 2 by have := hi i; omega)
        norm_num [B]
        linarith
  obtain ⟨hl, hu⟩ := score o (by norm_num) reset (first 0 (by decide)) 2
    (fun j hj => first _ (by omega)) pos rate
  refine ⟨hl, ?_⟩
  norm_num [B] at hu
  linarith

theorem Orbit.two (o : Orbit d U) (hi : ∀ i, d i ≤ 2)
    (sp : ∀ i, d i ≠ 1 → d (i+1) = 1) (first : d 0 = 1) (pos : ∀ i, 0 < U i)
    (rate : ∀ i, 2^d i * U (i+1) = 3*U i) :
    1 < 2^(o.h 0)*U 0 - (o.z 0 : ℝ) ∧
    3*1*(2^(o.h 0)*U 0 - (o.z 0 : ℝ)) ≤ (3*5-1:ℝ)*2^(o.h 0) + 1 := by
  have reset : Reset d 7 := by
    intro i hd
    refine ⟨1, fun j hj => ?_, ?_⟩
    · rw [show j = 0 by omega, Nat.add_zero]
      exact sp i hd
    · have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hi i)
      norm_num [B]
      linarith
  obtain ⟨hl, hu⟩ := score o (by norm_num) reset first 0 (by omega) pos rate
  refine ⟨hl, ?_⟩
  norm_num [B] at hu
  linarith

end
end CollatzConjecture.PhaseSpacing

namespace CollatzConjecture.PhaseSpacing

/-- Every proposed exponent fixes both components of the next state. -/
private def sharpFollows : ℕ → State → Bool
  | 0, _ => true
  | n+1, v =>
    (List.range (v.h+1)).any fun j =>
      let t : ℤ := 2^v.h*(0-1)+3*v.a+1
      let w : State := ⟨v.h-j, t / 2^(j+1)⟩
      decide (2^(j+1)*w.a = t ∧ Valid w) && sharpFollows n w

private theorem sharpFollows_of_steps (w : ℕ → State) (b : ℕ → ℕ) (n i : ℕ)
    (h : ∀ j < n, Step 1 0 (w (i+j)) (b (i+j)) (w (i+j+1))) :
    sharpFollows n (w i) = true := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have first := h 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero] at first
    obtain ⟨pos,len,eq,ok⟩ := first
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [hj] at len eq
    have tail : sharpFollows n (w (i+1)) = true := by
      apply ih
      intro k hk
      rw [show i+1+k = i+(k+1) by omega]
      exact h (k+1) (by omega)
    rw [sharpFollows,List.any_eq_true]
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    have div : (2^(w i).h * (0-1) + 3*(w i).a + 1) / 2^(j+1) = (w (i+1)).a := by
      rw [← eq, Int.mul_ediv_cancel_left _ (by positivity)]
    dsimp only
    rw [div,show (w i).h-j = (w (i+1)).h by omega]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨eq,ok⟩,tail⟩

private def sharpResidue (d : ℕ) (c : ℤ) (r : ℕ) : Bool :=
  decide (r%3 ≠ 0 ∧ ((2:ℤ)^d*r+c)%9 = 7) &&
    (List.range d).all (fun j => decide (1 ≤ j → (2^j*r)%9 ∉ ([4,7] : List ℕ)))

private theorem sharpResidue_ok {d y : ℕ} {c : ℤ} (unit : y % 3 ≠ 0)
    (parent : ∀ j : ℕ, 1 ≤ j → j < d → (2^j*y)%9 ∉ ([4,7] : List ℕ))
    (mod9 : ((2:ℤ)^d*y+c)%9 = 7) :
    (List.range 9).any (sharpResidue d c) = true := by
  rw [List.any_eq_true]
  refine ⟨y%9,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  rw [sharpResidue,Bool.and_eq_true,List.all_eq_true]
  constructor
  · apply decide_eq_true
    constructor
    · rw [Nat.mod_mod_of_dvd y (by decide : 3 ∣ 9)]
      exact unit
    · rw [Int.add_emod,Int.mul_emod] at mod9 ⊢
      simpa only [Int.natCast_emod,Nat.cast_ofNat,Int.emod_emod] using mod9
  · intro j hj
    apply decide_eq_true
    rw [Nat.mul_mod_mod]
    exact fun p => parent j p (List.mem_range.mp hj)

private def case3 (h i : ℕ) : Bool :=
  let a := (i:ℤ)-10
  let c := 2^(3-h)*a
  !(decide (Valid ⟨h,a⟩ ∧ 3*17*a > ((4*17-3*65:ℤ)*2^h-17) ∧
    17*a < (65:ℤ)*2^h-17 ∧ ((2:ℤ)^3*7+c)%9 = 7) && sharpFollows 3 ⟨h,a⟩)

private def case2 (h i : ℕ) : Bool :=
  let a := (i:ℤ)-7
  let c := 2^(2-h)*a
  if decide (Valid ⟨h,a⟩ ∧ 3*1*a > ((4*1-3*5:ℤ)*2^h-1) ∧
    1*a < (5:ℤ)*2^h-1) && (List.range 9).any (sharpResidue 2 c) &&
    sharpFollows 1 ⟨h,a⟩ then decide (c = -6 ∨ c = 0 ∨ c = 6) else true

private theorem table3 :
    (List.range 3).all (fun h => (List.range 25).all (case3 h)) = true := by
  decide +kernel

private theorem table2 :
    (List.range 2).all (fun h => (List.range 16).all (case2 h)) = true := by
  decide +kernel

/-- At residue seven the strict three-clock bounds leave no continuation. -/
theorem no_three {e y : ℕ} {c : ℤ} {v : State} (res : y % 9 = 7)
    (mod9 : ((2:ℤ)^3*y+c)%9 = 7) (edge : Step 3 c root e v)
    (lower : 3*17*v.a > ((4*17-3*65:ℤ)*2^v.h-17))
    (upper : 17*v.a < (65:ℤ)*2^v.h-17)
    (ones : ∃ (w : ℕ → State) (b : ℕ → ℕ), w 0 = v ∧ ∀ i < 3, Step 1 0 (w i) (b i) (w (i+1))) :
    False := by
  obtain ⟨w,b,start,steps⟩ := ones
  have run : sharpFollows 3 v = true := by
    rw [← start]
    exact sharpFollows_of_steps w b 3 0 (by simpa using steps)
  obtain ⟨ep,len,eq,ok⟩ := edge
  simp only [root,pow_zero,one_mul,mul_zero,add_zero,zero_add,sub_add_cancel] at len eq
  have hlt : v.h < 3 := by omega
  have hp : (2:ℤ)^v.h ≤ 4 :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show v.h ≤ 2 by omega)
  let i := (v.a+10).toNat
  have ir : (i:ℤ)-10 = v.a := by unfold i; omega
  have il : i < 25 := by unfold i; omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp table3 v.h (List.mem_range.mpr hlt))
    i (List.mem_range.mpr il)
  unfold case3 at h
  dsimp only at h
  rw [ir,show 3-v.h = e by omega,eq] at h
  have mm : ((2:ℤ)^3*7+c)%9 = 7 := by
    have r : (y:ℤ)%9 = 7 := by omega
    rw [Int.add_emod,Int.mul_emod] at mod9 ⊢
    rw [r] at mod9
    exact mod9
  have yes := decide_eq_true (show Valid v ∧ 3*17*v.a > ((4*17-3*65:ℤ)*2^v.h-17) ∧
    17*v.a < (65:ℤ)*2^v.h-17 ∧ ((2:ℤ)^3*7+c)%9 = 7 from ⟨ok,lower,upper,mm⟩)
  simp only [yes,run,Bool.and_self,Bool.not_true,Bool.false_eq_true] at h

/-- The strict two-clock bounds and the first following step force one of
three signed offsets. -/
theorem two_cases {e y : ℕ} {c : ℤ} {v : State} (unit : y % 3 ≠ 0)
    (parent : ∀ j : ℕ, 1 ≤ j → j < 2 → (2^j*y)%9 ∉ ([4,7] : List ℕ))
    (mod9 : ((2:ℤ)^2*y+c)%9 = 7) (edge : Step 2 c root e v)
    (lower : 3*1*v.a > ((4*1-3*5:ℤ)*2^v.h-1))
    (upper : 1*v.a < (5:ℤ)*2^v.h-1)
    (ones : ∃ (w : ℕ → State) (b : ℕ → ℕ), w 0 = v ∧ ∀ i < 1, Step 1 0 (w i) (b i) (w (i+1))) :
    c = -6 ∨ c = 0 ∨ c = 6 := by
  obtain ⟨w,b,start,steps⟩ := ones
  have run : sharpFollows 1 v = true := by
    rw [← start]
    exact sharpFollows_of_steps w b 1 0 (by simpa using steps)
  obtain ⟨ep,len,eq,ok⟩ := edge
  simp only [root,pow_zero,one_mul,mul_zero,add_zero,zero_add,sub_add_cancel] at len eq
  have hlt : v.h < 2 := by omega
  have hp : (2:ℤ)^v.h ≤ 2 :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show v.h ≤ 1 by omega)
  let i := (v.a+7).toNat
  have ir : (i:ℤ)-7 = v.a := by unfold i; omega
  have il : i < 16 := by unfold i; omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp table2 v.h (List.mem_range.mpr hlt))
    i (List.mem_range.mpr il)
  have rr := sharpResidue_ok unit parent mod9
  unfold case2 at h
  dsimp only at h
  rw [ir,show 2-v.h = e by omega,eq] at h
  have yes := decide_eq_true (show Valid v ∧ 3*1*v.a > ((4*1-3*5:ℤ)*2^v.h-1) ∧
    1*v.a < (5:ℤ)*2^v.h-1 from ⟨ok,lower,upper⟩)
  simp only [yes,rr,run,Bool.and_self,↓reduceIte] at h
  exact of_decide_eq_true h

end CollatzConjecture.PhaseSpacing

namespace CollatzConjecture.PhaseSpacing

private instance minusStepDec (d : ℕ) (c : ℤ) (v : State) (e : ℕ) (w : State) :
    Decidable (Step d c v e w) := by unfold Step; infer_instance

/-- All successors of one state, including every possible choice of exponent. -/
private def minusOptions (d : ℕ) (c : ℤ) (v : State) : List State :=
  (List.range (v.h+d+1)).filterMap fun e =>
    let w : State := ⟨v.h+d-e,(2^v.h*(c-1)+3*v.a+1)/2^e⟩
    if Step d c v e w then some w else none

private theorem minusMem {d e : ℕ} {c : ℤ} {v w : State} (step : Step d c v e w) :
    w ∈ minusOptions d c v := by
  have height := step.2.1
  have num := step.2.2.1
  have same : (⟨v.h+d-e,(2^v.h*(c-1)+3*v.a+1)/2^e⟩ : State)=w := by
    cases w with
    | mk H A =>
      change e+H=v.h+d at height
      change (2:ℤ)^e*A=2^v.h*(c-1)+3*v.a+1 at num
      rw [←num,show v.h+d-e=H by omega]
      simp
  apply List.mem_filterMap.mpr
  refine ⟨e,List.mem_range.mpr (by omega),?_⟩
  simp only [same,step,ite_true]

private abbrev Families := List (List State)

/-- Each list describes the alternatives for one visitor. A new visitor
is admitted at the root at every step. -/
private def minusMove (d : ℕ) (c : ℤ) (L : Families) : Families :=
  ([root]::L).map fun S => S.flatMap (minusOptions d c)

private def minusLive (d : ℕ → ℕ) (c : ℕ → ℤ) (i : ℕ) (L : Families) : Prop :=
  ∀ S ∈ L, ∃ (v : ℕ → State) (e : ℕ → ℕ), v 0 ∈ S ∧
    ∀ j, Step (d (i+j)) (c (i+j)) (v j) (e j) (v (j+1))

private theorem minusAdvance {d : ℕ → ℕ} {c : ℕ → ℤ} {i : ℕ} {L : Families}
    (vis : ∃ v e, Path (fun j => d (i+j)) (fun j => c (i+j)) v e)
    (live : minusLive d c i L) : minusLive d c (i+1) (minusMove (d i) (c i) L) := by
  intro S mem
  obtain ⟨T,src,rfl⟩ := List.mem_map.mp mem
  have keep : ∃ (v : ℕ → State) (e : ℕ → ℕ), v 0 ∈ T ∧
      ∀ j, Step (d (i+j)) (c (i+j)) (v j) (e j) (v (j+1)) := by
    rcases List.mem_cons.mp src with rfl|old
    · obtain ⟨v,e,p⟩ := vis
      exact ⟨v,e,by simp [p.start],p.step⟩
    · exact live _ old
  obtain ⟨v,e,start,each⟩ := keep
  refine ⟨fun j => v (j+1), fun j => e (j+1),?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨_,start,minusMem (by simpa using each 0)⟩
  · intro j
    simpa only [Nat.add_right_comm i 1 j,Nat.add_assoc] using each (j+1)

private def minusRun : ℕ → Bool → Families → Bool
  | 0,_,L => L.all fun S => !S.isEmpty
  | n+1,unit,L => (L.all fun S => !S.isEmpty) &&
      (minusRun n false (minusMove 1 0 L) ||
        (!unit && ([-6,0,6] : List ℤ).any fun f => minusRun n true (minusMove 2 f L)))

private theorem minusNonempty {d : ℕ → ℕ} {c : ℕ → ℤ} {i : ℕ} {L : Families}
    (live : minusLive d c i L) : (L.all fun S => !S.isEmpty)=true := by
    apply List.all_eq_true.mpr
    intro S hs
    obtain ⟨v,e,h,_⟩ := live S hs
    cases S with
    | nil => contradiction
    | cons _ _ => rfl

private theorem minusSound {d : ℕ → ℕ} {c : ℕ → ℤ}
    (sp : ∀ i, d i ≠ 1 → d (i+1)=1)
    (ok : ∀ i, (d i=1 ∧ c i=0) ∨ (d i=2 ∧ (c i = -6 ∨ c i=0 ∨ c i=6)))
    (vis : ∀ i, ∃ v e, Path (fun j => d (i+j)) (fun j => c (i+j)) v e)
    (n i : ℕ) (unit : Bool) (forced : unit=true → d i=1)
    (L : Families) (live : minusLive d c i L) : minusRun n unit L=true := by
  induction n generalizing i unit L with
  | zero => exact minusNonempty live
  | succ n ih =>
    rw [minusRun,Bool.and_eq_true]
    refine ⟨minusNonempty live,?_⟩
    have next := minusAdvance (vis i) live
    rcases ok i with ⟨di,ci⟩|⟨di,ci⟩
    · apply Bool.or_eq_true_iff.mpr
      left
      rw [di,ci] at next
      exact ih _ false (by simp) _ next
    · apply Bool.or_eq_true_iff.mpr
      right
      have flag : unit=false := by cases unit <;> simp_all
      simp only [flag,Bool.not_false,Bool.true_and]
      apply List.any_eq_true.mpr
      refine ⟨c i,by rcases ci with h|h|h <;> simp [h],?_⟩
      rw [di] at next
      exact ih _ true (fun _ => sp i (by omega)) _ next

/-- No aligned visitor can start at a defect of charge −6 when every
defect is followed by a unit gap and fresh visitors start everywhere. -/
theorem no_minus {d : ℕ → ℕ} {c : ℕ → ℤ} (sp : ∀ i, d i ≠ 1 → d (i+1)=1)
    (ok : ∀ i, (d i=1 ∧ c i=0) ∨ (d i=2 ∧ (c i = -6 ∨ c i=0 ∨ c i=6)))
    (vis : ∀ i, ∃ v e, Path (fun j => d (i+j)) (fun j => c (i+j)) v e)
    (i : ℕ) : c i ≠ -6 := by
  intro h
  have tag := ok i
  have di : d i=2 := by omega
  have initial : minusLive d c i [] := by simp [minusLive]
  have next := minusAdvance (vis i) initial
  rw [di,h] at next
  have allowed := minusSound sp ok vis 9 (i+1) true (fun _ => sp i (by omega)) _ next
  have empty : minusRun 9 true (minusMove 2 (-6) [])=false := by decide +kernel
  simp [empty] at allowed

#print axioms no_minus
end CollatzConjecture.PhaseSpacing

namespace CollatzConjecture.PhaseSpacing

private theorem plus_first {w : State} {e : ℕ} (ep : 0 < e)
    (hk : e+w.h=2) (ha : (2:ℤ)^e*w.a=6) : w=⟨1,3⟩ := by
  rcases w with ⟨h,a⟩
  change e+h=2 at hk
  change (2:ℤ)^e*a=6 at ha
  rcases (show e=1 ∨ e=2 by omega) with rfl|rfl
  · norm_num at ha
    rw [show h=1 by omega,show a=3 by omega]
  · norm_num at ha
    omega

private theorem plus_second {w : State} {e : ℕ} (s : Step 1 0 ⟨1,3⟩ e w) :
    w=⟨0,2⟩ := by
  rcases w with ⟨h,a⟩
  obtain ⟨ep,hk,ha,hv⟩ := s
  change e+h=2 at hk
  change (2:ℤ)^e*a=8 at ha
  change (a+2^h)%2=1 at hv
  rcases (show e=1 ∨ e=2 by omega) with rfl|rfl
  · rw [show h=1 by omega] at hv
    norm_num at ha hv
    omega
  · norm_num at ha
    rw [show h=0 by omega,show a=2 by omega]

private theorem plus_repeat {w : State} {e d : ℕ} {c : ℤ}
    (ok : (d=1 ∧ c=0) ∨ (d=2 ∧ (c=0 ∨ c=6))) (s : Step d c ⟨0,2⟩ e w) :
    d=2 ∧ c=0 ∧ w=⟨1,3⟩ := by
  obtain ⟨ep,hk,ha,hv⟩ := s
  change e+w.h=0+d at hk
  change (w.a+2^w.h)%2=1 at hv
  rcases ok with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩
  · change (2:ℤ)^e*w.a=6 at ha
    rw [show e=1 by omega] at ha
    rw [show w.h=0 by omega] at hv
    norm_num at ha hv
    omega
  · exact ⟨rfl,rfl,plus_first ep hk ha⟩
  · change (2:ℤ)^e*w.a=12 at ha
    rcases (show e=1 ∨ e=2 by omega) with rfl|rfl
    · rw [show w.h=1 by omega] at hv
      norm_num at ha hv
      omega
    · rw [show w.h=0 by omega] at hv
      norm_num at ha hv
      omega

/-- Fee six forces the visitor to loop, but the associated integer recurrence
would make a positive integer divisible by arbitrarily high powers of eight. -/
theorem no_plus {d x : ℕ → ℕ} (sp : ∀ i, d i ≠ 1 → d (i+1)=1)
    (ok : ∀ i, (d i=1 ∧ fee x d i=0) ∨ (d i=2 ∧ (fee x d i=0 ∨ fee x d i=6)))
    (vis : ∀ i, ∃ v e, Path (fun j => d (i+j)) (fun j => fee x d (i+j)) v e)
    (i : ℕ) : fee x d i ≠ 6 := by
  intro six
  obtain ⟨v,e,p⟩ := vis i
  have edge (j : ℕ) : Step (d (i+j)) (fee x d (i+j)) (v j) (e j) (v (j+1)) :=
    p.step j
  have follow (j : ℕ) (two : d (i+j)=2) (w : v (j+1)=⟨1,3⟩) :
      d (i+j+1)=1 ∧ fee x d (i+j+1)=0 ∧ v (j+2)=⟨0,2⟩ := by
    have one := sp (i+j) (by omega)
    have z : fee x d (i+j+1)=0 := by have := ok (i+j+1); omega
    have s := edge (j+1)
    rw [← Nat.add_assoc,one,z,w] at s
    exact ⟨one,z,plus_second s⟩
  have first : v 2=⟨0,2⟩ := by
    have two : d i=2 := by have := ok i; omega
    have s := edge 0
    rw [Nat.add_zero,p.start,two,six] at s
    exact (follow 0 two (plus_first s.1 s.2.1 s.2.2.1)).2.2
  have div (n j : ℕ) (w : v j=⟨0,2⟩) : 8^n ∣ x (i+j)+7 := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      have s := edge j
      rw [w] at s
      obtain ⟨two,c,hv⟩ := plus_repeat (ok _) s
      obtain ⟨one,z,next⟩ := follow j two hv
      have eq : 9*(x (i+j)+7) = 8*(x (i+(j+2))+7) := by
        unfold fee at c z
        rw [two] at c
        rw [one] at z
        norm_num at c z
        rw [show i+(j+2)=i+j+1+1 by omega]
        omega
      apply ((show Nat.Coprime 8 9 by decide).pow_left (n+1)).dvd_of_dvd_mul_left
      rw [eq,pow_succ']
      exact Nat.mul_dvd_mul_left 8 (ih (j+2) next)
  let N := x (i+2)+7
  have small : 8^N ≤ N := Nat.le_of_dvd (by omega) (div N 2 first)
  exact (Nat.lt_two_pow_self (n:=N)).not_ge ((Nat.pow_le_pow_left (by decide : 2≤8) N).trans small)

#print axioms no_plus

end CollatzConjecture.PhaseSpacing

namespace CollatzConjecture.PhaseSpacing
variable {d x : ℕ → ℕ} {U : ℕ → ℝ}

private theorem compare_price {a h y z b n : ℕ} {u : ℝ} (pa : a = 2^h) (pb : 0 < b)
    (fy : 1 < u - y ∧ 3*(b:ℝ)*(u-y) ≤ 3*n)
    (fz : 1 < (a:ℝ)*u - z ∧
      3*(b:ℝ)*((a:ℝ)*u - z) ≤ (3*n-(b:ℝ))*a + b) :
    3*(b:ℤ)*((z:ℤ)-2^h*y) > (4*b-3*(n:ℤ))*2^h-b ∧
    (b:ℤ)*((z:ℤ)-2^h*y) < (n:ℤ)*2^h-b := by
  have hp : 0 < (a:ℝ) := by rw [pa]; positivity
  have hq : 0 < (b:ℝ) := by positivity
  have l : 3*(b:ℝ)*((z:ℝ)-a*y) > (4*b-3*(n:ℝ))*a-b := by
    linarith only [fz.2,mul_lt_mul_of_pos_left fy.1 (mul_pos hp hq)]
  have r : (b:ℝ)*((z:ℝ)-a*y) < (n:ℝ)*a-b := by
    linarith only [mul_le_mul_of_nonneg_left fy.2 hp.le,mul_lt_mul_of_pos_left fz.1 hq]
  rw [pa] at l r
  exact ⟨by exact_mod_cast l,by exact_mod_cast r⟩

def Price {d : ℕ → ℕ} {U : ℕ → ℝ} (b n : ℕ) (o : Orbit d U) :=
  1 < 2^(o.h 0)*U 0 - (o.z 0 : ℝ) ∧
  3*(b:ℝ)*(2^(o.h 0)*U 0 - (o.z 0 : ℝ)) ≤
    (3*(n:ℝ)-b)*2^(o.h 0) + b

private theorem Envelope.carry (m : Envelope x d U) (i : ℕ) {b n L : ℕ}
    (pb : 0 < b) (ones : ∀ j < L, d (i+(1+j)) = 1)
    (bill : ∀ o : Orbit (fun j => d (i+1+j)) (fun j => U (i+1+j)), Price b n o) :
    ∃ v e, Step (d i) (fee x d i) root e v ∧
      3*(b:ℤ)*v.a > (4*b-3*(n:ℤ))*2^v.h-b ∧ (b:ℤ)*v.a < (n:ℤ)*2^v.h-b ∧
      ∃ (w : ℕ → State) (q : ℕ → ℕ), w 0=v ∧
        ∀ j < L, Step 1 0 (w j) (q j) (w (j+1)) := by
  obtain ⟨o,hz,hh⟩ := m.visit i
  obtain ⟨p,z,h⟩ := m.visit (i+1)
  have a : 1 < U (i+1) - (x (i+1) : ℝ) ∧
      3*(b:ℝ)*(U (i+1)-x (i+1)) ≤ 3*n := by
    simpa [Price,h,z] using bill p
  have bill' : ∀ o : Orbit (fun j => d (i+(1+j))) (fun j => U (i+(1+j))),
      Price b n o := by
    rw [show (fun j => d (i+(1+j))) = (fun j => d (i+1+j)) by funext j; rw [Nat.add_assoc],
        show (fun j => U (i+(1+j))) = (fun j => U (i+1+j)) by funext j; rw [Nat.add_assoc]]
    exact bill
  have f := bill' (o.shift 1)
  have F : 1 < (((2:ℕ)^o.h 1:ℕ):ℝ)*U (i+1) - o.z 1 ∧
      3*(b:ℝ)*((((2:ℕ)^o.h 1:ℕ):ℝ)*U (i+1) - o.z 1) ≤
        (3*(n:ℝ)-b)*(((2:ℕ)^o.h 1:ℕ):ℝ) + b := by
    push_cast
    exact f
  have t := compare_price (h:=o.h 1) rfl pb a F
  have u := o.path (x:=fun j => x (i+j)) (fun j => m.odd _) hz hh
  let v := o.state (fun j => x (i+j))
  have path : Path (fun j => d (i+j)) (fun j => fee x d (i+j)) v o.e := by
    rw [show (fun j => fee x d (i+j)) =
      fee (fun j => x (i+j)) (fun j => d (i+j)) by funext j; simp only [fee,Nat.add_assoc]]
    exact u
  have step := path.step 0
  rw [path.start] at step
  refine ⟨v 1,o.e 0,step,t.1,t.2,fun j => v (1+j),fun j => o.e (1+j),rfl,?_⟩
  intro j hj
  have edge := path.step (1+j)
  rw [m.tight _ (ones j hj),ones j hj,Nat.add_assoc 1 j 1] at edge
  exact edge

private theorem Envelope.residue (m : Envelope x d U) (i : ℕ) (h : d i ≠ 1) :
    ((2:ℤ)^d i * x (i+1) + fee x d i)%9 = 7 := by
  have := m.prev i h
  unfold fee
  omega

theorem Envelope.two_bound (m : Envelope x d U)
    (hi : ∀ i, d i ≤ 3) (res : ∀ i, d i=3 → x (i+1)%9=7)
    (sp : ∀ i, d i ≠ 1 → d (i+1)=1)
    (long : ∀ i, d i = 3 → ∀ j : ℕ, 1 ≤ j → j ≤ 3 → d (i+j) = 1) (i : ℕ) :
    d i ≤ 2 := by
  by_contra! bad
  have di : d i = 3 := by have := hi i; omega
  have first (j : ℕ) (hj : j < 3) : d (i+(1+j)) = 1 :=
    long i di _ (by omega) (by omega)
  have bill (o : Orbit (fun j => d (i+1+j)) (fun j => U (i+1+j))) : Price 17 65 o := by
    exact o.three (fun _ => hi _)
      (fun j a => by rw [← Nat.add_assoc]; exact sp _ a)
      (fun j a k l r => by rw [← Nat.add_assoc]; exact long _ a k l r)
      (fun j hj => by rw [Nat.add_assoc]; exact first j hj) (fun _ => m.pos _)
      (fun j => by rw [← Nat.add_assoc]; exact m.rate _)
  obtain ⟨v,e,t,l,r,w⟩ := m.carry i (by decide : 0 < 17) first bill
  have md := m.residue i (by omega)
  rw [di] at t md
  exact no_three (res i di) md t l r w

theorem Envelope.alternatives (m : Envelope x d U)
    (hi : ∀ i, d i ≤ 2) (sp : ∀ i, d i ≠ 1 → d (i+1)=1) (i : ℕ) :
    (d i=1 ∧ fee x d i=0) ∨
      (d i=2 ∧ (fee x d i = -6 ∨ fee x d i=0 ∨ fee x d i=6)) := by
  by_cases one : d i = 1
  · exact Or.inl ⟨one,m.tight _ one⟩
  have di : d i = 2 := by have := hi i; have := m.lo i; omega
  have first (j : ℕ) (hj : j < 1) : d (i+(1+j)) = 1 := by
    rw [show j=0 by omega]
    exact sp i one
  have bill (o : Orbit (fun j => d (i+1+j)) (fun j => U (i+1+j))) : Price 1 5 o := by
    exact o.two (fun _ => hi _)
      (fun j a => by rw [← Nat.add_assoc]; exact sp _ a) (sp i one) (fun _ => m.pos _)
      (fun j => by rw [← Nat.add_assoc]; exact m.rate _)
  obtain ⟨v,e,t,l,r,w⟩ := m.carry i (by decide : 0 < 1) first bill
  have md := m.residue i one
  have pa := m.parent i
  rw [di] at t md pa
  exact Or.inr ⟨di,two_cases (m.unit _) pa md t l r w⟩

theorem Envelope.paths (m : Envelope x d U) (i : ℕ) :
    ∃ v e, Path (fun j => d (i+j)) (fun j => fee x d (i+j)) v e := by
  obtain ⟨o,hz,hh⟩ := m.visit i
  rw [show (fun j => fee x d (i+j)) = fee (fun j => x (i+j)) (fun j => d (i+j))
        by funext j; simp only [fee,Nat.add_assoc]]
  exact ⟨_,_,o.path (fun j => m.odd _) hz hh⟩

/-- The chosen minima realize all the gap digits by genuine odd steps. -/
theorem Envelope.realized (m : Envelope x d U)
    (hi : ∀ i, d i ≤ 3) (res : ∀ i, d i=3 → x (i+1)%9=7)
    (sp : ∀ i, d i ≠ 1 → d (i+1)=1)
    (long : ∀ i, d i = 3 → ∀ j : ℕ, 1 ≤ j → j ≤ 3 → d (i+j) = 1) :
    ∀ i, d i ≤ 2 ∧ 2^d i*x (i+1)=3*x i+1 := by
  have bd := m.two_bound hi res sp long
  have alt := m.alternatives bd sp
  have minus := no_minus sp alt m.paths
  have plus := no_plus (x:=x) sp
    (fun i => by have := alt i; have := minus i; omega) m.paths
  intro i
  have z : fee x d i = 0 := by
    have := alt i; have := minus i; have := plus i; omega
  refine ⟨bd i,?_⟩
  have z' := (sub_eq_zero.mp z).symm
  exact_mod_cast z'

#print axioms Envelope.two_bound
#print axioms Envelope.alternatives
#print axioms Envelope.realized
end CollatzConjecture.PhaseSpacing
