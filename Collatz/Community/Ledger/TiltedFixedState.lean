import Collatz.Community.Ledger.PairClockApplications
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A pure power for the inverse fees of consistent two-arm charts

The signed target grade and intercept are both fixed by consistency.
Center the two arms by adding 1 and divide their discrepancy by the larger
ternary coefficient. A one-step contraction with factor 999/1000 in the
tilted law gives exponential decay at any fixed target except (0,0).
The statements fixed_target, weighted_fees, fee2001 cover all clocks,
any initial state and every odd affine stride. The larger exponent 2.04
uses different constants and is a separate paper estimate.
-/

namespace CollatzConjecture.TiltedFixedState
open PairClockTail

private theorem branches_odd (x : State) (h : ¬Even x.2) :
    (left x).1 = x.1+1 ∧ (right x).1 = x.1-1 := by
  rcases x with ⟨e,d⟩
  change ¬Even d at h
  rcases e with (_ | k) | (_ | k) <;>
    simp [left,right,AffinePairAbsorptionKernel.step,h]
  omega

private theorem branches_even (x : State) (h : Even x.2) :
    (left x).1 = x.1 ∧ (right x).1 = x.1 := by
  rcases x with ⟨e,d⟩
  change Even d at h
  cases e <;> simp [left,right,AffinePairAbsorptionKernel.step,h]

end CollatzConjecture.TiltedFixedState

namespace CollatzConjecture.TiltedFixedState
noncomputable section

private def fifth (x : ℝ) : ℝ := x ^ (-(1:ℝ)/5)

/-- A supporting line for the negative fifth power at 1. -/
private theorem fifth_tangent {z : ℝ} (hz : 0 < z) :
    1 - (z-1)/5 ≤ fifth z := by
  rw [fifth,Real.rpow_def_of_pos hz]
  linarith [Real.log_le_sub_one_of_pos hz,Real.add_one_le_exp (Real.log z * (-(1:ℝ)/5))]

private theorem fifth_mix {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (sum : u+v=1) :
    fifth (u*a+v*b) ≤ u*fifth a+v*fifth b := by
  let m := u*a+v*b
  have hm : 0 < m := by
    rcases lt_or_eq_of_le hu with pos | eq
    · dsimp only [m]
      positivity
    · have pos : 0 < v := by linarith
      dsimp only [m]
      positivity
  have bound (z : ℝ) (hz : 0 < z) :
      fifth m * (1 - (z/m-1)/5) ≤ fifth z := by
    have fpos : 0 ≤ fifth m := Real.rpow_nonneg hm.le _
    have le := mul_le_mul_of_nonneg_left (fifth_tangent (div_pos hz hm)) fpos
    have restore : fifth m * fifth (z/m) = fifth z := by
      rw [fifth,fifth,←Real.mul_rpow hm.le (div_pos hz hm).le,
        mul_div_cancel₀ z hm.ne']
      rfl
    exact le.trans_eq restore
  have sums : u*(1 - (a/m-1)/5)+v*(1 - (b/m-1)/5) = 1 := by
    field_simp
    have mdef : m = u*a+v*b := rfl
    linear_combination 6*m*sum + mdef
  calc
    _ = fifth m * (u*(1 - (a/m-1)/5)+v*(1 - (b/m-1)/5)) := by rw [sums,mul_one]
    _ = u*(fifth m * (1 - (a/m-1)/5))+v*(fifth m * (1 - (b/m-1)/5)) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (bound a ha) hu)
      (mul_le_mul_of_nonneg_left (bound b hb) hv)

private theorem fifth_cert {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (h : 1 ≤ x*r^5) :
    fifth x ≤ r := by
  have eq : (fifth x)^5 = 1/x := by
    rw [fifth,←Real.rpow_mul_natCast hx.le]
    norm_num [Real.rpow_neg_one,one_div]
  by_contra! gt
  have bad := pow_lt_pow_left₀ gt hr.le (by decide : (5:ℕ) ≠ 0)
  rw [eq] at bad
  exact h.not_gt (by rw [mul_comm]; exact (lt_div_iff₀ hx).mp bad)

private def Admissible (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ fifth x + 3*fifth y ≤ 4*(999/1000)

private theorem admissible_cert {x y r s : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hs : 0 < s)
    (h : 1 ≤ x*r^5) (k : 1 ≤ y*s^5) (l : r+3*s ≤ 4*(999/1000)) :
    Admissible x y := by
  refine ⟨hx,hy,?_⟩
  linarith [fifth_cert hx hr h, fifth_cert hy hs k]

private theorem admissible_mix {x y a b c d : ℝ} (hab : Admissible a b)
    (hcd : Admissible c d) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (sum : u+v=1)
    (ex : x=u*a+v*c) (ey : y=u*b+v*d) : Admissible x y := by
  obtain ⟨ha,hb,h1⟩ := hab
  obtain ⟨hc,hd,h2⟩ := hcd
  have hp (p q : ℝ) (h : 0 < p) (k : 0 < q) : 0 < u*p+v*q := by
    rcases lt_or_eq_of_le hu with pos | eq
    · positivity
    · have pos : 0 < v := by linarith
      positivity
  rw [ex,ey]
  refine ⟨hp _ _ ha hc,hp _ _ hb hd,?_⟩
  linarith only [fifth_mix ha hc hu hv sum,fifth_mix hb hd hu hv sum,
    mul_le_mul_of_nonneg_left h1 hu,mul_le_mul_of_nonneg_left h2 hv,sum]

private theorem admissible_center {h : ℝ} (hh : 2/3 ≤ h) (hu : h ≤ 1) :
    Admissible (3/(3+h)) ((3+3*h/2)/(3+h)) := by
  have hp : 0 < h := by linarith
  have lower : Admissible (9/11) (12/11) := by
    apply admissible_cert (r := 1041/1000) (s := 983/1000) <;> norm_num
  have upper : Admissible (3/4) (9/8) := by
    apply admissible_cert (r := 1060/1000) (s := 977/1000) <;> norm_num
  apply admissible_mix lower upper (11*(1-h)/(3+h)) (4*(3*h-2)/(3+h))
  · have : 0 ≤ 1-h := by linarith
    positivity
  · have : 0 ≤ 3*h-2 := by linarith
    positivity
  all_goals field_simp
  all_goals ring

theorem hold_ratio {v h : ℝ} (hv : 0 ≤ v) (hh : 2/3 ≤ h) (hu : h ≤ 1) :
    ((3+|v-h|/2)/(3+v))^(-(1:ℝ)/5) +
      3*((3+3*v/2)/(3+v))^(-(1:ℝ)/5) ≤ 4*(999/1000) := by
  have hp : 0 < h := by linarith
  suffices fin : Admissible ((3+|v-h|/2)/(3+v)) ((3+3*v/2)/(3+v)) from fin.2.2
  have center := admissible_center hh hu
  rcases le_total v h with le | ge
  · have first : Admissible ((3+h/2)/3) 1 := by
      apply admissible_cert (r := 980/1000) (s := 1)
      · positivity
      · norm_num
      · norm_num
      · norm_num
      · linarith
      · norm_num
      · norm_num
    rw [abs_of_nonpos (sub_nonpos.mpr le)]
    apply admissible_mix first center (3*(h-v)/(h*(3+v))) ((3+h)*v/(h*(3+v)))
    · have := sub_nonneg.mpr le
      positivity
    · positivity
    all_goals field_simp
    all_goals ring
  · have last : Admissible (1/2) (3/2) := by
      apply admissible_cert (r := 1149/1000) (s := 923/1000) <;> norm_num
    rw [abs_of_nonneg (sub_nonneg.mpr ge)]
    apply admissible_mix center last ((3+h)/(3+v)) ((v-h)/(3+v))
    · positivity
    · have := sub_nonneg.mpr ge
      positivity
    all_goals field_simp
    all_goals ring

#print axioms hold_ratio
end
end CollatzConjecture.TiltedFixedState

/-!
# Centered coordinates for the integer pair chain

At even offsets the right branch acts by pure multiplication.
At odd offsets the outward branch has 2U'=U±1, and the inward
branch has 2U'=3U±1/3^k, with k the level after the move.
-/
namespace CollatzConjecture.TiltedFixedState
open PairClockTail
noncomputable section
set_option maxHeartbeats 1800000

def H (e : ℤ) : ℝ := 1/3^e.toNat - 1/3^(-e).toNat
def U (x : State) : ℝ := (x.2 : ℝ)/3^level x + H x.1
def sizeU (x : State) : ℝ := 3 + |U x|

theorem H_zero : H 0 = 0 := by simp [H]

private theorem H_pos (k : ℕ) : H (.ofNat k) = 1/3^k-1 := by simp [H]
private theorem H_neg (k : ℕ) : H (.negSucc k) = 1-1/3^(k+1) := by simp [H]

theorem H_bounds {e : ℤ} (he : e ≠ 0) : 2/3 ≤ |H e| ∧ |H e| ≤ 1 := by
  have bound (k : ℕ) : 0 ≤ (1:ℝ)/3^(k+1) ∧ (1:ℝ)/3^(k+1) ≤ 1/3 :=
    ⟨by positivity,one_div_le_one_div_of_le (by norm_num)
      (by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
        (show 1≤k+1 by omega)))⟩
  rcases e with (_|k)|k
  · exact (he rfl).elim
  · rw [H_pos,abs_of_nonpos (by linarith [bound k])]
    constructor <;> linarith [bound k]
  rw [H_neg,abs_of_nonneg (by linarith [bound k])]
  constructor <;> linarith [bound k]

private theorem pow_odd (k : ℕ) : (3:ℤ)^k%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ];omega

private theorem cast_half (z : ℤ) (p : z%2=0) : ((z/2 : ℤ):ℝ)=(z:ℝ)/2 := by
  apply (eq_div_iff (by norm_num : (2:ℝ)≠0)).mpr
  exact_mod_cast (show z/2*2=z by omega)

theorem scale_even (x : State) (he : Even x.2) :
    U (left x) = (U x + H x.1)/2 ∧ U (right x) = 3*U x/2 := by
  have ez : Even (0:ℤ) := by norm_num
  have no : ¬Even (1:ℤ) := by norm_num
  rcases x with ⟨e|e,D⟩
  · change Even D at he
    have p := Int.even_iff.mp he
    have o := pow_odd e
    simp only [left,right,U,level,AffinePairAbsorptionKernel.step,he,ez,no,↓reduceIte,H_pos]
    rw [cast_half _ p,cast_half (3*D+1-3^e) (by omega)]
    push_cast
    constructor <;> simp only [Int.natAbs] <;> field_simp <;> ring
  change Even D at he
  have p := Int.even_iff.mp he
  have o := pow_odd (e+1)
  simp only [left,right,U,level,AffinePairAbsorptionKernel.step,he,ez,no,↓reduceIte,H_neg]
  rw [cast_half _ p,cast_half (3*D+3^(e+1)-1) (by omega)]
  push_cast
  constructor <;> simp only [Int.natAbs] <;> field_simp <;> ring

theorem odd_moves (x : State) (he : ¬Even x.2) :
    (2*U (left x) = U x-1 ∨ ∃ k : ℕ, 2*U (left x) = 3*U x-1/3^k) ∧
    (2*U (right x) = U x+1 ∨ ∃ k : ℕ, 2*U (right x) = 3*U x+1/3^k) := by
  have ez : Even (0:ℤ) := by norm_num
  have no : ¬Even (1:ℤ) := by norm_num
  rcases x with ⟨e,D⟩
  change ¬Even D at he
  have off : D%2=1 := by rw [Int.even_iff] at he; omega
  rcases e with (_|k)|(_|k)
  case' ofNat.zero => refine ⟨.inl ?_,.inl ?_⟩
  case' ofNat.succ => have o := pow_odd k; refine ⟨.inl ?_,.inr ⟨k,?_⟩⟩
  case' negSucc.zero => refine ⟨.inr ⟨0,?_⟩,.inl ?_⟩
  case' negSucc.succ => have o := pow_odd (k+1); refine ⟨.inr ⟨k+1,?_⟩,.inl ?_⟩
  all_goals
    simp only [U,level,left,right,AffinePairAbsorptionKernel.step,he,ez,no,↓reduceIte,H_pos,H_neg,Int.natAbs]
    rw [cast_half _ (by omega)]
    push_cast
    simp only [pow_succ,pow_zero]
    field_simp
    ring

private theorem grow {x y : State} (h : |U x-2*U y|≤1 ∨ |3*U x-2*U y|≤1) :
    sizeU x ≤ 2*sizeU y := by
  have a := le_abs_self (U y)
  have b := neg_le_abs (U y)
  have u : |U x| ≤ 2*|U y|+1 := by
    rw [abs_le]
    rcases h with h|h <;> rw [abs_le] at h <;> constructor <;> linarith
  unfold sizeU
  linarith

theorem scale_odd (x : State) (he : ¬Even x.2) :
    sizeU x ≤ 2*sizeU (left x) ∧ sizeU x ≤ 2*sizeU (right x) := by
  have bound (k : ℕ) : 0 ≤ (1:ℝ)/3^k ∧ (1:ℝ)/3^k ≤ 1 :=
    ⟨by positivity,by simpa using (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (show (1:ℝ) ≤ 3^k from one_le_pow₀ (by norm_num)))⟩
  obtain ⟨l,r⟩ := odd_moves x he
  constructor
  · apply grow
    rcases l with h|⟨k,h⟩
    · left; rw [abs_le]; constructor <;> linarith
    · right; rw [abs_le]; constructor <;> linarith [bound k]
  apply grow
  rcases r with h|⟨k,h⟩
  · left; rw [abs_le]; constructor <;> linarith
  · right; rw [abs_le]; constructor <;> linarith [bound k]

end
end CollatzConjecture.TiltedFixedState

namespace CollatzConjecture.TiltedFixedState
open PairClockTail AffinePairAbsorptionKernel Finset
noncomputable section

/-- Tilted probability of a specified terminal pair, including its displacement. -/
def fixedMass (y : State) : ℕ → State → ℝ
  | 0, x => if x = y then 1 else 0
  | n+1, x => (fixedMass y n (left x) + 3 * fixedMass y n (right x)) / 4

theorem fixedMass_nonneg (y : State) (n : ℕ) (x : State) : 0 ≤ fixedMass y n x := by
  induction n generalizing x with
  | zero => rw [fixedMass]; split <;> norm_num
  | succ n ih =>
    rw [fixedMass]
    exact div_nonneg (add_nonneg (ih _) (mul_nonneg (by norm_num) (ih _))) (by norm_num)

/-- Contracting the potential bounds arrivals at any state where it is positive. -/
theorem fixedMass_bound {f : State → ℝ} (hf : ∀ u, 0 ≤ f u)
    (hd : ∀ u, (f (left u) + 3 * f (right u)) / 4 ≤ 999/1000 * f u)
    {y : State} (hy : 0 < f y) (x : State) (n : ℕ) :
    fixedMass y n x ≤ (999/1000)^n * f x / f y := by
  rw [le_div_iff₀ hy]
  induction n generalizing x with
  | zero =>
    rw [fixedMass, pow_zero, one_mul]
    split
    · subst x; rw [one_mul]
    · rw [zero_mul]; exact hf x
  | succ n ih =>
    rw [fixedMass, pow_succ]
    have h := mul_le_mul_of_nonneg_left (hd x) (by positivity : 0 ≤ (999/1000:ℝ)^n)
    linarith only [h, ih (left x), ih (right x)]

private theorem shifted_geometric (k : ℕ) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^k * (999/1000)^n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖(999/1000 : ℝ)‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  have hs := ((summable_nat_add_iff 1).mpr h).mul_right (1000 / 999)
  refine hs.congr fun n => ?_
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem fixedMass_moment {f : State → ℝ} (hf : ∀ u, 0 ≤ f u)
    (hd : ∀ u, (f (left u) + 3 * f (right u)) / 4 ≤ 999/1000 * f u)
    {y : State} (hy : 0 < f y) (x : State) (k : ℕ) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^k * fixedMass y n x) := by
  refine Summable.of_nonneg_of_le (fun n =>
    mul_nonneg (by positivity) (fixedMass_nonneg y n x)) ?_
    ((shifted_geometric k).mul_right (f x / f y))
  intro n
  rw [mul_assoc, ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (fixedMass_bound hf hd hy x n) (by positivity)

private theorem fixed_split_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (N * 2), f j) =
      (∑ j ∈ range N, f (2*j)) + ∑ j ∈ range N, f (2*j+1) := by
  induction N with
  | zero => simp
  | succ N prev =>
    rw [Nat.succ_mul, sum_range_succ, sum_range_succ, prev, sum_range_succ, sum_range_succ,
      Nat.mul_comm N 2]
    ring

private def fixed_weighted (y : State) (n : ℕ) (x : State) (z : ℕ) : ℝ :=
  if (run x.1 x.2 z n) = y then (3:ℝ)^shortcutOddCount n z / 4^n else 0

private theorem fixed_branch (y : State) (n : ℕ) (x : State) (a b j : ℕ) :
    fixed_weighted y (n+1) x (2*(a*j)+b) =
    ((3:ℝ)^(b%2) / 4) * fixed_weighted y n (if b%2 = 0 then left x else right x)
      (((if b%2 = 0 then 1 else 3) * a) * j + shortcutStep b) := by
  have parity : (2*(a*j)+b)%2 = b%2 := by omega
  have state : step x.1 x.2 ((2*(a*j)+b:ℕ):ℤ) = if b%2 = 0 then left x else right x := by
    split
    · have he : Even ((2*(a*j)+b:ℕ):ℤ) := by rw [Int.even_iff]; omega
      simp only [step, left, he, show Even (0:ℤ) by decide, ↓reduceIte]
    · have ho : ¬Even ((2*(a*j)+b:ℕ):ℤ) := by rw [Int.even_iff]; omega
      simp only [step, right, ho, show ¬Even (1:ℤ) by decide, ↓reduceIte]
  have val : shortcutStep (2*(a*j)+b) =
      ((if b%2 = 0 then 1 else 3) * a) * j + shortcutStep b := by
    rw [Nat.add_comm, shortcutStep_add_two_mul, mul_assoc, Nat.add_comm]
  unfold fixed_weighted
  rw [run, state, cast_shortcut, shortcutOddCount_succ_mod, parity, val, pow_add, pow_succ]
  split_ifs <;> ring

private theorem fixed_weighted_sum (y : State) (n : ℕ) (x : State) (a b : ℕ) (ha : Odd a) :
    (∑ j ∈ range (2^n), fixed_weighted y n x (a*j+b)) = fixedMass y n x := by
  induction n generalizing x a b with
  | zero => simp [fixed_weighted, run, fixedMass, shortcutOddCount]
  | succ n ih =>
    have half (c : ℕ) :
        (∑ j ∈ range (2^n), fixed_weighted y (n+1) x (2*(a*j)+c)) =
          ((3:ℝ)^(c%2) / 4) * fixedMass y n (if c%2 = 0 then left x else right x) := by
      simp only [fixed_branch, ← mul_sum]
      rw [ih]
      split <;> exact Odd.mul (by decide) ha
    have even (j : ℕ) : a*(2*j)+b = 2*(a*j)+b := by ring
    have odd (j : ℕ) : a*(2*j+1)+b = 2*(a*j)+(a+b) := by ring
    rw [pow_succ, fixed_split_sum]
    simp only [even, odd, half]
    have par := Nat.odd_iff.mp ha
    rw [fixedMass]
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · rw [h, show (a+b)%2 = 1 by omega]
      simp only [↓reduceIte, one_ne_zero]
      ring
    · rw [h, show (a+b)%2 = 0 by omega]
      simp only [↓reduceIte, one_ne_zero]
      ring

/-- Physical cells reaching a fixed pair contribute their exact tilted weights. -/
theorem fixedMass_physical (y : State) (n : ℕ) (x : State) (a b : ℕ) (ha : Odd a) :
    fixedMass y n x = ∑ t ∈ range (2^n),
      if run x.1 x.2 ((a*t+b:ℕ):ℤ) n = y
      then (3:ℝ)^shortcutOddCount n (a*t+b) / 4^n else 0 :=
  (fixed_weighted_sum y n x a b ha).symm

private theorem fixed_fee_point (n h p : ℕ) {c : ℝ} (hc : 0 < c) :
    1 / (3:ℝ)^(19+h-p) / (c * 2^n / 3^h)^2 ≤
      3^h / 4^n * (3^p / (3^19 * c^2)) := by
  have trunc : (3:ℝ)^19 * 3^h / 3^p ≤ 3^(19+h-p) := by
    rw [div_le_iff₀ (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ 1 / ((3:ℝ)^19 * 3^h / 3^p) / (c * 2^n / 3^h)^2 :=
      div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity) trunc) (by positivity)
    _ = _ := by
      rw [show (4:ℝ)^n = (2^n)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
      field_simp

/-- Total charge of all physical cells at a clock with the specified exact
terminal state. This includes every odd affine stride and every translation. -/
def cellFee (y x : State) (a b p : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ range (2^n),
    if run x.1 x.2 ((a*t+b:ℕ):ℤ) n = y then
      1 / (3:ℝ)^(19 + shortcutOddCount n (a*t+b) - p) /
        (c * 2^n / 3^shortcutOddCount n (a*t+b))^2
    else 0

theorem cellFee_le (y x : State) (a b : ℕ) (ha : Odd a) (p : ℕ) {c : ℝ} (hc : 0 < c)
    (n : ℕ) :
    cellFee y x a b p c n ≤ fixedMass y n x * (3^p / (3^19 * c^2)) := by
  rw [cellFee, fixedMass_physical y n x a b ha, sum_mul]
  refine sum_le_sum fun t _ => ?_
  split
  · exact fixed_fee_point n _ p hc
  · rw [zero_mul]

theorem cellFee_moment {f : State → ℝ} (hf : ∀ u, 0 ≤ f u)
    (hd : ∀ u, (f (left u) + 3 * f (right u)) / 4 ≤ 999/1000 * f u)
    {y : State} (hy : 0 < f y) (x : State) (a b : ℕ) (ha : Odd a)
    (p : ℕ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^k * cellFee y x a b p c n) := by
  refine Summable.of_nonneg_of_le ?_ ?_
    ((fixedMass_moment hf hd hy x k).mul_right (3^p / (3^19 * c^2)))
  · intro n
    refine mul_nonneg (by positivity) (sum_nonneg fun t _ => ?_)
    split <;> positivity
  · intro n
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cellFee_le y x a b ha p hc n) (by positivity)

end
end CollatzConjecture.TiltedFixedState

namespace CollatzConjecture.TiltedFixedState
open PairClockTail
noncomputable section

private def amp (x : State) : ℝ := sizeU x ^ (-(1:ℝ)/5)
private def raw (x : State) : ℝ := (7/4:ℝ)^x.1 * amp x

def escapeWeight (x : State) : ℝ := if x = (0,0) then 0 else raw x

private theorem raw_pos (x : State) : 0 < raw x := by
  unfold raw amp sizeU
  positivity

theorem escapeWeight_pos {x : State} (hx : x ≠ (0,0)) : 0 < escapeWeight x := by
  rw [escapeWeight,ite_eq_right hx]
  exact raw_pos _

theorem escapeWeight_nonneg (x : State) : 0 ≤ escapeWeight x := by
  by_cases h : x = (0,0)
  · simp [escapeWeight,h]
  · exact (escapeWeight_pos h).le

private theorem raw_le (x : State) : escapeWeight x ≤ raw x := by
  unfold escapeWeight
  split
  · exact (raw_pos _).le
  · exact le_rfl

private theorem edge {x : State} (hx : x ≠ (0,0)) :
    ∃ h : ℝ, 2/3 ≤ h ∧ h ≤ 1 ∧ abs (|U x| - h) ≤ |U x + H x.1| := by
  by_cases g : x.1 = 0
  · have n : x.2 ≠ 0 := fun h => hx (Prod.ext g h)
    have b : 1 ≤ |U x| := by
      simp only [U,level,g,Int.natAbs_zero,pow_zero,div_one,H_zero,add_zero]
      exact_mod_cast (show (1:ℤ) ≤ |x.2| by have : 0 < |x.2| := abs_pos.mpr n; omega)
    refine ⟨1,by norm_num,le_rfl,?_⟩
    rw [g,H_zero,add_zero,abs_of_nonneg (sub_nonneg.mpr b)]
    linarith
  · obtain ⟨l,r⟩ := H_bounds g
    refine ⟨|H x.1|,l,r,?_⟩
    simpa only [abs_neg,sub_neg_eq_add] using abs_abs_sub_abs_le_abs_sub (U x) (-H x.1)

private theorem raw_hold {x : State} (hx : x ≠ (0,0)) (he : Even x.2) :
    (raw (left x) + 3 * raw (right x))/4 ≤ 999/1000 * raw x := by
  obtain ⟨h,lo,up,ineq⟩ := edge hx
  obtain ⟨l,r⟩ := scale_even x he
  have hl : 3+abs (|U x| - h) /2 ≤ sizeU (left x) := by
    rw [sizeU,l,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hr : 3+3*|U x|/2 = sizeU (right x) := by
    rw [sizeU,r,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by norm_num : (0:ℝ)<3)]
  have hd : 0 < sizeU x := by unfold sizeU; positivity
  have hor := hold_ratio (abs_nonneg (U x)) lo up
  have part := Real.rpow_le_rpow_of_nonpos
    (show 0 < (3+abs (|U x| - h) /2)/(3+|U x|) by positivity)
    (div_le_div_of_nonneg_right hl hd.le) (by norm_num : -(1:ℝ)/5 ≤ 0)
  rw [hr] at hor
  have sub : (sizeU (left x)/sizeU x)^(-(1:ℝ)/5) +
      3 * (sizeU (right x)/sizeU x)^(-(1:ℝ)/5) ≤ 4*(999/1000) := by
    unfold sizeU at hor part ⊢
    linarith
  rw [Real.div_rpow (by unfold sizeU; positivity) hd.le,
    Real.div_rpow (by unfold sizeU; positivity) hd.le,←mul_div_assoc,←add_div] at sub
  have ht := (div_le_iff₀ (by positivity : 0 < sizeU x^(-(1:ℝ)/5))).mp sub
  obtain ⟨el,er⟩ := branches_even x he
  simp only [raw,amp,el,er]
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (7/4:ℝ)^x.1)]

private theorem amp_change {x y : State} (h : sizeU x ≤ 2*sizeU y) :
    amp y ≤ (1149/1000)*amp x := by
  have hp : 0 < sizeU x := by unfold sizeU; positivity
  have half : (1:ℝ)/2 ≤ sizeU y/sizeU x := (le_div_iff₀ hp).mpr (by linarith)
  have est := Real.rpow_le_rpow_of_nonpos (by norm_num) half (by norm_num : -(1:ℝ)/5 ≤ 0)
  have a : ((1:ℝ)/2)^(-(1:ℝ)/5) ≤ 1149/1000 := by
    have eq : (((1:ℝ)/2)^(-(1:ℝ)/5))^5 = 2 := by
      rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
      norm_num [Real.rpow_neg_one]
    exact le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by norm_num) (by rw [eq];norm_num)
  rw [Real.div_rpow (by unfold sizeU; positivity) hp.le] at est
  exact (div_le_iff₀ (by positivity : 0 < sizeU x ^ (-(1:ℝ)/5))).mp (est.trans a)

private theorem raw_jump {x : State} (he : ¬Even x.2) :
    (raw (left x) + 3 * raw (right x))/4 ≤ 999/1000 * raw x := by
  obtain ⟨l,r⟩ := scale_odd x he
  obtain ⟨a,b⟩ := branches_odd x he
  have hp : 0 ≤ (7/4:ℝ)^x.1 := by positivity
  have ha : 0 ≤ amp x := by unfold amp sizeU; positivity
  simp only [raw,a,b,zpow_add₀ (by norm_num : (7/4:ℝ) ≠ 0),
    zpow_sub₀ (by norm_num : (7/4:ℝ) ≠ 0),zpow_one]
  linarith only [mul_le_mul_of_nonneg_left (amp_change l) hp,
    mul_le_mul_of_nonneg_left (amp_change r) hp,mul_nonneg hp ha]

/-- One-step contraction under the physical 1:3 weights. -/
theorem contraction (x : State) :
    (escapeWeight (left x) + 3 * escapeWeight (right x))/4 ≤
    999/1000 * escapeWeight x := by
  by_cases hx : x = (0,0)
  · subst x
    rw [show left (0,0) = (0,0) by decide,show right (0,0) = (0,0) by decide]
    simp [escapeWeight]
  have step : (raw (left x) + 3 * raw (right x))/4 ≤ 999/1000 * raw x := by
    by_cases he : Even x.2
    · exact raw_hold hx he
    · exact raw_jump he
  rw [show escapeWeight x = raw x from ite_eq_right hx]
  linarith only [raw_le (left x),raw_le (right x),step]

theorem fixed_target {y : State} (hy : y ≠ (0,0)) (x : State) (n : ℕ) :
    fixedMass y n x ≤ (999/1000)^n * escapeWeight x / escapeWeight y :=
  fixedMass_bound escapeWeight_nonneg contraction (escapeWeight_pos hy) x n

/-- Every polynomial clock weight on the inverse square sum, before
discarding inconsistent intercept lifts or taking the best price. -/
theorem weighted_fees {y : State} (hy : y ≠ (0,0)) (x : State)
    (a b : ℕ) (ha : Odd a) (p : ℕ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^k * cellFee y x a b p c n) :=
  cellFee_moment escapeWeight_nonneg contraction (escapeWeight_pos hy) x a b ha p hc k

#print axioms contraction
#print axioms fixed_target
#print axioms weighted_fees
end
end CollatzConjecture.TiltedFixedState

open CollatzConjecture.PairClockTail
namespace CollatzConjecture.TiltedFixedState
open PairClockTail AffinePairAbsorptionKernel Finset
noncomputable section

def charge (p : ℕ) (c : ℝ) (n h : ℕ) : ℝ :=
  1 / (3:ℝ)^(19+h-p) / (c * 2^n / 3^h)^((2001:ℝ)/1000)

private theorem extra_unit : (3/2:ℝ)^((1:ℝ)/1000) ≤ 1001/1000 := by
  have pow : ((3/2:ℝ)^((1:ℝ)/1000))^1000 = 3/2 := by
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/2)]
    norm_num
  have lb := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/1000) (1000:ℕ)
  rw [show (1:ℝ)+1/1000=1001/1000 by norm_num] at lb
  apply le_of_pow_le_pow_left₀ (by decide : (1000:ℕ) ≠ 0) (by norm_num)
  rw [pow]
  exact le_trans (by norm_num : (3:ℝ)/2 ≤ 1 + (↑(1000:ℕ) : ℝ)*(1/1000)) lb

theorem extra_bound {n h : ℕ} (hh : h ≤ n) (p : ℕ) {c : ℝ} (hc : 0 < c) :
    charge p c n h ≤ (1 / (3:ℝ)^(19+h-p) / (c * 2^n / 3^h)^2) *
      ((1/c)^((1:ℝ)/1000) * (1001/1000)^n) := by
  let d : ℝ := c * 2^n / 3^h
  have hd : 0 < d := by unfold d; positivity
  have a : 1/d ≤ 1/c * (3/2)^n := by
    rw [div_pow]
    unfold d
    field_simp
    exact pow_le_pow_right₀ (by norm_num) hh
  have h1 := Real.rpow_le_rpow (by positivity) a (by norm_num : (0:ℝ) ≤ 1/1000)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3/2),mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/2)] at h1
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) extra_unit n)
    (show 0 ≤ (1/c)^((1:ℝ)/1000) by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity))
  unfold charge
  change 1 / (3:ℝ)^(19+h-p) / d^((2001:ℝ)/1000) ≤ 1 / (3:ℝ)^(19+h-p) / d^2 *
    (1/d)^((1:ℝ)/1000)
  rw [show (2001:ℝ)/1000 = (↑(2:ℕ):ℝ)+1/1000 by norm_num,Real.rpow_add hd,
     Real.rpow_natCast,Real.div_rpow (by norm_num) hd.le,Real.one_rpow]
  rw [div_mul_eq_div_div,div_eq_mul_one_div _ (d^((1:ℝ)/1000))]

def higherFee (y x : State) (a b p : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ range (2^n), if run x.1 x.2 ((a*t+b:ℕ):ℤ) n = y
    then charge p c n (shortcutOddCount n (a*t+b)) else 0

theorem fee2001 {y : State} (hy : y ≠ (0,0)) (x : State)
    (a b : ℕ) (ha : Odd a) (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n => higherFee y x a b p c n) := by
  let K := escapeWeight x / escapeWeight y * (3^p / (3^19*c^2)) * (1/c)^((1:ℝ)/1000)
  have s := summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 999/1000*(1001/1000)) (by norm_num)
  apply Summable.of_nonneg_of_le _ _ (s.mul_right K)
  · intro n
    unfold higherFee
    refine sum_nonneg fun t _ => ?_
    split
    · unfold charge
      positivity
    · exact le_rfl
  intro n
  let C := (1/c)^((1:ℝ)/1000) * (1001/1000:ℝ)^n
  calc
    _ ≤ cellFee y x a b p c n * C := by
      rw [higherFee,cellFee,sum_mul]
      apply sum_le_sum
      intro t _
      have nb (m z : ℕ) : shortcutOddCount m z ≤ m := by
        clear C
        induction m with
        | zero => simp [shortcutOddCount]
        | succ n ih => rw [shortcutOddCount_succ_last]; omega
      split
      · exact extra_bound (nb n _) p hc
      · simp
    _ ≤ fixedMass y n x * (3^p / (3^19*c^2)) * C :=
      mul_le_mul_of_nonneg_right (cellFee_le y x a b ha p hc n) (by unfold C; positivity)
    _ ≤ ((999/1000)^n * escapeWeight x / escapeWeight y) * (3^p / (3^19*c^2)) * C :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (fixed_target hy x n) (by positivity)) (by unfold C; positivity)
    _ = _ := by unfold K C; rw [mul_pow]; ring

#print axioms fee2001
end
end CollatzConjecture.TiltedFixedState
