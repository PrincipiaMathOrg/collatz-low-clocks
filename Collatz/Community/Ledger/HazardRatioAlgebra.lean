import Mathlib

/- HR/RR conversion + standardization gap + Jensen/length-bias/frailty
finite algebra (delegate lean-aab560ffeadf, thinking-f notes
n-22e0c1758b etc.). Abstract algebra only: persistence, exit0 and
gamma are NOT established here. lean-a backup draft, do-not-submit
until taken properly. -/

namespace HazardRatioAlgebra

/-- HR=2: risk ratio (1-S^2)/(1-S) = 1+S for S != 1. -/
theorem rr_two {S : ℝ} (hS : S ≠ 1) :
    (1 - S ^ 2) / (1 - S) = 1 + S := by
  rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm hS))]
  ring

/-- HR=3: risk ratio (1-S^3)/(1-S) = 1+S+S^2 for S != 1. -/
theorem rr_three {S : ℝ} (hS : S ≠ 1) :
    (1 - S ^ 3) / (1 - S) = 1 + S + S ^ 2 := by
  rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm hS))]
  ring

/-- For S in [0,1), HR=2 risk ratio is < 2 (strictly below HR). -/
theorem rr_two_lt {S : ℝ} (h0 : 0 ≤ S) (h1 : S < 1) :
    (1 - S ^ 2) / (1 - S) < 2 := by
  rw [rr_two (ne_of_lt h1)]
  linarith

/-- For S in [0,1), HR=3 risk ratio is < 3. -/
theorem rr_three_lt {S : ℝ} (h0 : 0 ≤ S) (h1 : S < 1) :
    (1 - S ^ 3) / (1 - S) < 3 := by
  rw [rr_three (ne_of_lt h1)]
  have hS2 : S ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr h1) (show (0 : ℝ) < S + 1 by linarith)]
  linarith

/-- Exact instances: S=1/2 gives 3/2 (HR2) and 7/4 (HR3);
S=9/10 gives 19/10; S=1/10 gives 11/10. -/
theorem rr_instances :
    (1 - (1 / 2 : ℝ) ^ 2) / (1 - 1 / 2) = 3 / 2 ∧
    (1 - (1 / 2 : ℝ) ^ 3) / (1 - 1 / 2) = 7 / 4 ∧
    (1 - (9 / 10 : ℝ) ^ 2) / (1 - 9 / 10) = 19 / 10 ∧
    (1 - (1 / 10 : ℝ) ^ 2) / (1 - 1 / 10) = 11 / 10 := by
  norm_num

/-- Pooled gap arithmetic: 43/50 - 27/50 = 8/25, while the
equal-weight standardized mean of the two rates is 7/10. -/
theorem pooled_gap :
    (43 : ℝ) / 50 - 27 / 50 = 8 / 25 ∧
    ((43 : ℝ) / 50 + 27 / 50) / 2 = 7 / 10 := by
  norm_num

/-- Standardization: a common-weight convex combination of two
stratum rates lies between them, so common weights cannot create
a gap outside the stratum range. -/
theorem standardized_between {a b w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hab : a ≤ b) :
    a ≤ w * a + (1 - w) * b ∧ w * a + (1 - w) * b ≤ b := by
  constructor <;> nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hab),
    mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hab)]

/-- Jensen numeric instances from the delegate. -/
theorem jensen_instances :
    (1 + 1 / 4 : ℝ) / 2 = 5 / 8 ∧ (5 : ℝ) / 8 > 1 / 2 ∧
    (1 + 1 / 16 : ℝ) / 2 = 17 / 32 ∧ (17 : ℝ) / 32 > 1 / 4 := by
  norm_num

/-- Two-point Jensen for the square (finite convex Jensen):
((x+y)/2)^2 <= (x^2+y^2)/2, with gap (x-y)^2/4. -/
theorem jensen_sq (x y : ℝ) :
    ((x + y) / 2) ^ 2 ≤ (x ^ 2 + y ^ 2) / 2 ∧
    (x ^ 2 + y ^ 2) / 2 - ((x + y) / 2) ^ 2 = (x - y) ^ 2 / 4 := by
  constructor
  · nlinarith [sq_nonneg (x - y)]
  · ring

/-- Length-bias instance T in {1,3} equiprobable:
E[T]=2, E[T^2]/E[T]=5/2, E[T^2]/(2E[T])=5/4. -/
theorem length_bias_instance :
    ((1 : ℝ) + 3) / 2 = 2 ∧ ((1 : ℝ) ^ 2 + 3 ^ 2) / 2 / 2 = 5 / 2 ∧
    ((1 : ℝ) ^ 2 + 3 ^ 2) / 2 / (2 * 2) = 5 / 4 := by
  norm_num

/-- Two-point length-bias floor: for positive x,y,
(x^2+y^2)/(2(x+y)) >= (x+y)/4, i.e. E[T^2]/(2E[T]) >= E[T]/2
in the equiprobable two-point case. -/
theorem length_bias_floor {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x + y) / 4 ≤ (x ^ 2 + y ^ 2) / (2 * (x + y)) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (x + y))]
  nlinarith [sq_nonneg (x - y)]

/-- Frailty mixture survival: equal mixture of hazard 1/2
(survival (1/2)^t) and hazard 0 (survival 1). -/
noncomputable def mixSurv (t : ℕ) : ℝ := ((1 / 2 : ℝ) ^ t + 1) / 2

/-- Population hazard of the equal h=1/2,0 mixture at time t is
1/(2^(t+1)+2): values 1/4, 1/6, 1/10 at t=0,1,2, declining
purely by selection although each group hazard is constant. -/
theorem mix_hazard (t : ℕ) :
    1 - mixSurv (t + 1) / mixSurv t = 1 / (2 ^ (t + 1) + 2 : ℝ) := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
  have hrel : (1 / 2 : ℝ) ^ t * 2 ^ t = 1 := by
    rw [← mul_pow]; norm_num
  have hR : 1 / (2 ^ (t + 1) + 2 : ℝ)
      = (1 / 2 : ℝ) ^ t / (2 + 2 * (1 / 2 : ℝ) ^ t) := by
    rw [pow_succ]
    field_simp
    linarith [hrel]
  rw [hR]
  unfold mixSurv
  rw [pow_succ]
  field_simp
  ring

theorem mix_hazard_values :
    1 - mixSurv 1 / mixSurv 0 = 1 / 4 ∧
    1 - mixSurv 2 / mixSurv 1 = 1 / 6 ∧
    1 - mixSurv 3 / mixSurv 2 = 1 / 10 := by
  unfold mixSurv
  norm_num

/-- The mixture population hazard strictly declines in t. -/
theorem mix_hazard_strictAnti :
    StrictAnti (fun t : ℕ => 1 / (2 ^ (t + 1) + 2 : ℝ)) := by
  intro a b hab
  apply one_div_lt_one_div_of_lt
  · positivity
  · have h : (2 : ℝ) ^ (a + 1) < 2 ^ (b + 1) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith

end HazardRatioAlgebra
