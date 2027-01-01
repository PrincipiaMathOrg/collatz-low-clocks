import Mathlib

/- E_peak sharp stage 11 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 13 and 14, theta cap values at G = 3/2, and the
seven-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage11

theorem d_values :
    (2 / 3 : ℚ) ^ 13 - (1 / 3 : ℚ) ^ 13 = 8191 / 1594323 ∧
    (2 / 3 : ℚ) ^ 14 - (1 / 3 : ℚ) ^ 14 = 5461 / 1594323 := by
  constructor <;> norm_num

theorem theta_caps_at_three_half :
    43 / 16 + 5 * (3 / 2 : ℚ) / 16 + 26 / 10000 = 63177 / 20000 ∧
    17 / 8 + 2 * (3 / 2 : ℚ) / 3 + 1 / 1000 = 1563 / 500 ∧
    7 / 4 + 43 * (3 / 2 : ℚ) / 72 + 1 / 1000 = 15881 / 6000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_seven_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 7) - (1 / 3 : ℚ) ^ (u + 7)
      = 128 / 2187 * (2 / 3 : ℚ) ^ u - 1 / 2187 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage11
