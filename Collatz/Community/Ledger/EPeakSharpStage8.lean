import Mathlib

/- E_peak sharp stage 8 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 7 and 8, theta cap values at G = 1/4, and the
four-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage8

theorem d_values :
    (2 / 3 : ℚ) ^ 7 - (1 / 3 : ℚ) ^ 7 = 127 / 2187 ∧
    (2 / 3 : ℚ) ^ 8 - (1 / 3 : ℚ) ^ 8 = 85 / 2187 := by
  constructor <;> norm_num

theorem theta_caps_at_quarter :
    43 / 16 + 5 * (1 / 4 : ℚ) / 16 + 26 / 10000 = 110729 / 40000 ∧
    17 / 8 + 2 * (1 / 4 : ℚ) / 3 + 1 / 1000 = 3439 / 1500 ∧
    7 / 4 + 43 * (1 / 4 : ℚ) / 72 + 1 / 1000 = 68411 / 36000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_four_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 4) - (1 / 3 : ℚ) ^ (u + 4)
      = 16 / 81 * (2 / 3 : ℚ) ^ u - 1 / 81 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage8
