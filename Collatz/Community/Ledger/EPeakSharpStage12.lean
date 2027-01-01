import Mathlib

/- E_peak sharp stage 12 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 15 and 16, theta cap values at G = 7/4, and the
eight-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage12

theorem d_values :
    (2 / 3 : ℚ) ^ 15 - (1 / 3 : ℚ) ^ 15 = 32767 / 14348907 ∧
    (2 / 3 : ℚ) ^ 16 - (1 / 3 : ℚ) ^ 16 = 21845 / 14348907 := by
  constructor <;> norm_num

theorem theta_caps_at_seven_quarter :
    43 / 16 + 5 * (7 / 4 : ℚ) / 16 + 26 / 10000 = 129479 / 40000 ∧
    17 / 8 + 2 * (7 / 4 : ℚ) / 3 + 1 / 1000 = 4939 / 1500 ∧
    7 / 4 + 43 * (7 / 4 : ℚ) / 72 + 1 / 1000 = 100661 / 36000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_eight_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 8) - (1 / 3 : ℚ) ^ (u + 8)
      = 256 / 6561 * (2 / 3 : ℚ) ^ u - 1 / 6561 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage12
