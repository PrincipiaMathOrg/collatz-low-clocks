import Mathlib

/- E_peak sharp stage 6 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 3 and 4, theta cap values at G = 0, and the
one-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage6

theorem d_values :
    (2 / 3 : ℚ) ^ 3 - (1 / 3 : ℚ) ^ 3 = 7 / 27 ∧
    (2 / 3 : ℚ) ^ 4 - (1 / 3 : ℚ) ^ 4 = 5 / 27 := by
  constructor <;> norm_num

theorem theta_caps_at_zero :
    43 / 16 + 5 * (0 : ℚ) / 16 + 26 / 10000 = 26901 / 10000 ∧
    17 / 8 + 2 * (0 : ℚ) / 3 + 1 / 1000 = 1063 / 500 ∧
    7 / 4 + 43 * (0 : ℚ) / 72 + 1 / 1000 = 1751 / 1000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_one_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 1) - (1 / 3 : ℚ) ^ (u + 1)
      = 2 / 3 * (2 / 3 : ℚ) ^ u - 1 / 3 * (1 / 3 : ℚ) ^ u := by
  rw [pow_succ, pow_succ]
  ring

end EPeakSharpStage6
