import Mathlib

/- E_peak sharp stage 7 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 5 and 6, theta cap values at G = 1/2, and the
three-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage7

theorem d_values :
    (2 / 3 : ℚ) ^ 5 - (1 / 3 : ℚ) ^ 5 = 31 / 243 ∧
    (2 / 3 : ℚ) ^ 6 - (1 / 3 : ℚ) ^ 6 = 7 / 81 := by
  constructor <;> norm_num

theorem theta_caps_at_half :
    43 / 16 + 5 * (1 / 2 : ℚ) / 16 + 26 / 10000 = 56927 / 20000 ∧
    17 / 8 + 2 * (1 / 2 : ℚ) / 3 + 1 / 1000 = 3689 / 1500 ∧
    7 / 4 + 43 * (1 / 2 : ℚ) / 72 + 1 / 1000 = 36893 / 18000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_three_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 3) - (1 / 3 : ℚ) ^ (u + 3)
      = 8 / 27 * (2 / 3 : ℚ) ^ u - 1 / 27 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage7
