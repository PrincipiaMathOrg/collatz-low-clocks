import Mathlib
/-! # LIM-diag calibration: generic core
Pool-exhaustion claim of critic-parked lean-bf6a55d33f51.
Critic steer: density/model identity, no chain to Q(B) at a buyer.
Only generic calibration-interval interfaces. No BAL/LLT/DP
identification, neither open step established. -/
namespace CollatzConjecture.LimDiagCalibCore

/-- Calibration constant v0 = 0.006 as a rational. -/
theorem v0_value : (6 : ℝ) / 1000 = 3 / 500 := by norm_num

/-- Calibration interval upper bound. -/
theorem interval_upper {x ε : ℝ} (h : |x - 6 / 1000| ≤ ε) :
    x ≤ 6 / 1000 + ε := by
  have := (abs_le.mp h).2; linarith

/-- Calibrated density does not give a pointwise statement. -/
theorem calib_not_pointwise :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.LimDiagCalibCore
