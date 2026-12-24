import Mathlib

/- E_peak sharp stage 9 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 9 and 10, theta cap values at G = 3/4, and the
five-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage9

theorem d_values :
    (2 / 3 : ℚ) ^ 9 - (1 / 3 : ℚ) ^ 9 = 511 / 19683 ∧
    (2 / 3 : ℚ) ^ 10 - (1 / 3 : ℚ) ^ 10 = 341 / 19683 := by
  constructor <;> norm_num

theorem theta_caps_at_three_quarter :
    43 / 16 + 5 * (3 / 4 : ℚ) / 16 + 26 / 10000 = 116979 / 40000 ∧
    17 / 8 + 2 * (3 / 4 : ℚ) / 3 + 1 / 1000 = 1313 / 500 ∧
    7 / 4 + 43 * (3 / 4 : ℚ) / 72 + 1 / 1000 = 26387 / 12000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_five_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 5) - (1 / 3 : ℚ) ^ (u + 5)
      = 32 / 243 * (2 / 3 : ℚ) ^ u - 1 / 243 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage9
