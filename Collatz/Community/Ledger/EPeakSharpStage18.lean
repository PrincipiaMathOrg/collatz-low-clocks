import Mathlib

/- E_peak sharp stage 18 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 27 and 28, theta cap values at G = 13/4, and the
fourteen-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage18

theorem d_values :
    (2 / 3 : ℚ) ^ 27 - (1 / 3 : ℚ) ^ 27 = 134217727/7625597484987 ∧
    (2 / 3 : ℚ) ^ 28 - (1 / 3 : ℚ) ^ 28 = 89478485/7625597484987 := by
  constructor <;> norm_num

theorem theta_caps_at_thirteen_quarter :
    43 / 16 + 5 * (13 / 4 : ℚ) / 16 + 26 / 10000 = 148229/40000 ∧
    17 / 8 + 2 * (13 / 4 : ℚ) / 3 + 1 / 1000 = 6439/1500 ∧
    7 / 4 + 43 * (13 / 4 : ℚ) / 72 + 1 / 1000 = 132911/36000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_fourteen_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 14) - (1 / 3 : ℚ) ^ (u + 14)
      = 16384/4782969 * (2 / 3 : ℚ) ^ u - 1/4782969 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage18
