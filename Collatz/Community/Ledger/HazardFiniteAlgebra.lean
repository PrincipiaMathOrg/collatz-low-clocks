import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Hazard-diff converse / AIPW / timing / cloglog / IPCW-ESS finite
algebra (lean-a0d1e35e74ef). Abstract finite algebra only;
persistence is NOT established and there is no census instantiation.
Identification with exit0/H-rate' quantities and the gamma survival
consumer toward uniform gamma/StepOnS remain unproved links.
-/

namespace HazardFiniteAlgebra

/-- (1) Equal risk differences, unequal ratios; survival diffs equal. -/
theorem hazard_diff_converse :
    (11 : ℚ) / 100 - 1 / 100 = 50 / 100 - 40 / 100 ∧
    (11 : ℚ) / 100 - 1 / 100 = 1 / 10 ∧
    ((11 : ℚ) / 100) / (1 / 100) = 11 ∧
    ((50 : ℚ) / 100) / (40 / 100) = 5 / 4 ∧
    (1 - (1 : ℚ) / 100) - (1 - 11 / 100) = 1 / 10 ∧
    (1 - (40 : ℚ) / 100) - (1 - 50 / 100) = 1 / 10 := by
  norm_num

/-- AIPW expectation form: `m + π * (μ - m) / π_used`. -/
def aipw (mu m pi piUsed : ℚ) : ℚ := m + pi * (mu - m) / piUsed

/-- (2) One nuisance correct gives `μ`; both wrong gives `2μ`. -/
theorem aipw_cases {mu : ℚ} :
    aipw mu 0 (1 / 2) (1 / 2) = mu ∧
    aipw mu mu (1 / 2) (1 / 4) = mu ∧
    aipw mu 0 (1 / 2) (1 / 4) = 2 * mu := by
  unfold aipw
  constructor <;> norm_num <;> ring

/-- (2') Strata `μ = 1/5, 4/5`: both-wrong mean `1` vs true mean `1/2`. -/
theorem aipw_strata_mean :
    (aipw (1 / 5) 0 (1 / 2) (1 / 4) + aipw (4 / 5) 0 (1 / 2) (1 / 4)) / 2 = 1 ∧
    ((1 : ℚ) / 5 + 4 / 5) / 2 = 1 / 2 := by
  norm_num [aipw]

/-- (3) Timing: same final survival both orders, different intermediates. -/
theorem timing_orders :
    (1 - (1 : ℚ) / 2) * (1 - 1 / 10) = 9 / 20 ∧
    (1 - (1 : ℚ) / 10) * (1 - 1 / 2) = 9 / 20 ∧
    (1 - (1 : ℚ) / 2) = 1 / 2 ∧
    (1 - (1 : ℚ) / 10) = 9 / 10 ∧
    (1 : ℚ) / 2 + 1 / 10 = 3 / 5 := by
  norm_num

/-- (4) `p = 1/2, 3/4`: risk ratio `3/2`, risk difference `1/4`. -/
theorem rr_rd :
    ((3 : ℚ) / 4) / (1 / 2) = 3 / 2 ∧ (3 : ℚ) / 4 - 1 / 2 = 1 / 4 := by
  norm_num

/-- (4') Logit difference is `log 3`. -/
theorem logit_diff :
    Real.log ((3 / 4 : ℝ) / (1 - 3 / 4)) -
      Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) = Real.log 3 := by
  norm_num

/-- (4'') Complementary log-log difference is `log 2`. -/
theorem cloglog_diff :
    Real.log (-Real.log (1 - (3 / 4 : ℝ))) -
      Real.log (-Real.log (1 - (1 / 2 : ℝ))) = Real.log 2 := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h1 : -Real.log (1 - (3 / 4 : ℝ)) = 2 * Real.log 2 := by
    have : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]
    norm_num at this ⊢
    linarith [h4]
  have h2 : -Real.log (1 - (1 / 2 : ℝ)) = Real.log 2 := by
    have : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    norm_num at this ⊢
    linarith
  rw [h1, h2, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne']
  ring

/-- (5) ESS value and bounds. -/
theorem ess_bounds :
    (199 : ℚ) ^ 2 / (100 ^ 2 + 99) = 39601 / 10099 ∧
    39 / 10 < (199 : ℚ) ^ 2 / (100 ^ 2 + 99) ∧
    (199 : ℚ) ^ 2 / (100 ^ 2 + 99) < 4 := by
  norm_num

#print axioms hazard_diff_converse
#print axioms aipw_cases
#print axioms logit_diff
#print axioms cloglog_diff
#print axioms ess_bounds

end HazardFiniteAlgebra
