import Mathlib

/- E_peak sharp stage 10 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 11 and 12, theta cap values at G = 5/4, and the
six-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage10

theorem d_values :
    (2 / 3 : ℚ) ^ 11 - (1 / 3 : ℚ) ^ 11 = 2047 / 177147 ∧
    (2 / 3 : ℚ) ^ 12 - (1 / 3 : ℚ) ^ 12 = 455 / 59049 := by
  constructor <;> norm_num

theorem theta_caps_at_five_quarter :
    43 / 16 + 5 * (5 / 4 : ℚ) / 16 + 26 / 10000 = 123229 / 40000 ∧
    17 / 8 + 2 * (5 / 4 : ℚ) / 3 + 1 / 1000 = 4439 / 1500 ∧
    7 / 4 + 43 * (5 / 4 : ℚ) / 72 + 1 / 1000 = 89911 / 36000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_six_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 6) - (1 / 3 : ℚ) ^ (u + 6)
      = 64 / 729 * (2 / 3 : ℚ) ^ u - 1 / 729 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage10
