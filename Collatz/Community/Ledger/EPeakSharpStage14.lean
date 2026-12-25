import Mathlib

/- E_peak sharp stage 14 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 19 and 20, theta cap values at G = 9/4, and the
ten-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage14

theorem d_values :
    (2 / 3 : ℚ) ^ 19 - (1 / 3 : ℚ) ^ 19 = 524287 / 1162261467 ∧
    (2 / 3 : ℚ) ^ 20 - (1 / 3 : ℚ) ^ 20 = 349525 / 1162261467 := by
  constructor <;> norm_num

theorem theta_caps_at_nine_quarter :
    43 / 16 + 5 * (9 / 4 : ℚ) / 16 + 26 / 10000 = 135729 / 40000 ∧
    17 / 8 + 2 * (9 / 4 : ℚ) / 3 + 1 / 1000 = 1813 / 500 ∧
    7 / 4 + 43 * (9 / 4 : ℚ) / 72 + 1 / 1000 = 12379 / 4000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_ten_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 10) - (1 / 3 : ℚ) ^ (u + 10)
      = 1024 / 59049 * (2 / 3 : ℚ) ^ u - 1 / 59049 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage14
