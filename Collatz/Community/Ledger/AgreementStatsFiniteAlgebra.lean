import Mathlib

/-!
# Agreement finite algebra: weighted kappa, ICC, Fleiss/Randolph, CCC, BA

Abstract exact-rational examples guarding against agreement-statistic
misreadings in the exit0/H-rate and gamma survival consumer.  Persistence and
instantiation are NOT established; no census constants are asserted.
-/

namespace AgreementFiniteAlgebra

/-- Cohen/Fleiss-style kappa from observed and chance agreement. -/
def kappa (po pe : ℚ) : ℚ := (po - pe) / (1 - pe)

/-- ICC consistency form. -/
def iccConsistency (msb mse k : ℚ) : ℚ := (msb - mse) / (msb + (k - 1) * mse)

/-- ICC absolute-agreement form. -/
def iccAbsolute (msb mse msr n k : ℚ) : ℚ :=
  (msb - mse) / (msb + (k - 1) * mse + (k / n) * (msr - mse))

/-- Lin's concordance correlation coefficient. -/
def ccc (var₁ var₂ cov shift : ℚ) : ℚ :=
  2 * cov / (var₁ + var₂ + shift ^ 2)

/-- Pearson correlation from variances and covariance (unit-variance form
    is used in the example; general form needs square roots). -/
def pearsonUnit (cov : ℚ) : ℚ := cov

/-- Bland--Altman limits at a given multiplier of the sd. -/
def baLimits (mean sd mult : ℚ) : ℚ × ℚ :=
  (mean - mult * sd, mean + mult * sd)

/-! ## (1) 3×3 table: diag 60, adjacent 40, margins 50/40/10 (of 100) -/

theorem kappa_unweighted_example : kappa (60 / 100) (42 / 100) = 9 / 29 := by
  norm_num [kappa]

/-- Linear weights: observed `60/100 + (1/2)(40/100)`, chance `66/100`. -/
theorem kappa_linear_example :
    kappa (60 / 100 + (1 / 2) * (40 / 100)) (66 / 100) = 7 / 17 := by
  norm_num [kappa]

/-- Quadratic weights: observed `60/100 + (3/4)(40/100)`, chance `78/100`. -/
theorem kappa_quadratic_example :
    kappa (60 / 100 + (3 / 4) * (40 / 100)) (78 / 100) = 6 / 11 := by
  norm_num [kappa]

/-- Chance agreement from margins 50/40/10. -/
theorem chance_from_margins :
    (50 / 100 : ℚ) ^ 2 + (40 / 100) ^ 2 + (10 / 100) ^ 2 = 42 / 100 := by
  norm_num

/-- Weighted chance agreements, linear and quadratic, from the same margins.
    Adjacent ordered mass is `48/100`; far ordered mass is `10/100`. -/
theorem chance_linear :
    (42 / 100 : ℚ) + (1 / 2) * (48 / 100) = 66 / 100 := by norm_num

theorem chance_quadratic :
    (42 / 100 : ℚ) + (3 / 4) * (48 / 100) = 78 / 100 := by norm_num

theorem adjacent_mass :
    2 * ((50 / 100 : ℚ) * (40 / 100) + (40 / 100) * (10 / 100)) = 48 / 100 := by
  norm_num

/-- Weighting strictly raises kappa on this table: the three values are
    strictly ordered, so the choice of weights is not cosmetic. -/
theorem kappa_ordering : (9 / 29 : ℚ) < 7 / 17 ∧ (7 / 17 : ℚ) < 6 / 11 := by
  constructor <;> norm_num

/-! ## (2) ICC: MSB 19, MSE 1, MSR 21, n 10, k 2 -/

theorem icc_consistency_example : iccConsistency 19 1 2 = 9 / 10 := by
  norm_num [iccConsistency]

theorem icc_absolute_example : iccAbsolute 19 1 21 10 2 = 3 / 4 := by
  norm_num [iccAbsolute]

/-- Absolute agreement is strictly below consistency here: the rater
    mean-square term is exactly the gap. -/
theorem icc_absolute_lt_consistency :
    iccAbsolute 19 1 21 10 2 < iccConsistency 19 1 2 := by
  norm_num [iccAbsolute, iccConsistency]

/-! ## (3) Fleiss / Randolph / balanced, Pbar = 5/6 -/

theorem fleiss_example : kappa (5 / 6) (61 / 72) = -1 / 11 := by
  norm_num [kappa]

theorem randolph_example : kappa (5 / 6) (1 / 2) = 2 / 3 := by
  norm_num [kappa]

/-- Balanced case: chance agreement `3/4` gives kappa `1/3` at the same
    observed agreement, so the sign of Fleiss kappa is a chance-model
    artefact at fixed `Pbar`. -/
theorem balanced_example : kappa (5 / 6) (3 / 4) = 1 / 3 := by
  norm_num [kappa]

theorem fleiss_sign_artefact :
    kappa (5 / 6) (61 / 72) < 0 ∧ 0 < kappa (5 / 6) (1 / 2) := by
  constructor <;> norm_num [kappa]

/-! ## (4) Lin CCC: var 1,1, cov 9/10 -/

theorem ccc_shift_one : ccc 1 1 (9 / 10) 1 = 3 / 5 := by
  norm_num [ccc]

theorem ccc_shift_zero : ccc 1 1 (9 / 10) 0 = 9 / 10 := by
  norm_num [ccc]

/-- A unit location shift drops CCC strictly below Pearson at the same
    covariance: CCC penalises shift, Pearson does not. -/
theorem ccc_lt_pearson_of_shift :
    ccc 1 1 (9 / 10) 1 < pearsonUnit (9 / 10) := by
  norm_num [ccc, pearsonUnit]

/-- General: at zero shift and equal variances, CCC equals cov/var. -/
theorem ccc_zero_shift_equal_var (v cov : ℚ) (hv : v ≠ 0) :
    ccc v v cov 0 = cov / v := by
  unfold ccc
  field_simp
  ring

/-! ## (5) Bland--Altman: mean 1, sd 1/2, 2-sd limits -/

theorem ba_example : baLimits 1 (1 / 2) 2 = (0, 2) := by
  norm_num [baLimits]

theorem ba_width (mean sd mult : ℚ) :
    (baLimits mean sd mult).2 - (baLimits mean sd mult).1 = 2 * mult * sd := by
  simp [baLimits]
  ring

end AgreementFiniteAlgebra
