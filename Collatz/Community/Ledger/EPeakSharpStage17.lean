import Mathlib

/- E_peak sharp stage 17 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 25 and 26, theta cap values at G = 3, and the
thirteen-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage17

theorem d_values :
    (2 / 3 : ℚ) ^ 25 - (1 / 3 : ℚ) ^ 25 = 33554431/847288609443 ∧
    (2 / 3 : ℚ) ^ 26 - (1 / 3 : ℚ) ^ 26 = 22369621/847288609443 := by
  constructor <;> norm_num

theorem theta_caps_at_three :
    43 / 16 + 5 * (3 : ℚ) / 16 + 26 / 10000 = 9069/2500 ∧
    17 / 8 + 2 * (3 : ℚ) / 3 + 1 / 1000 = 2063/500 ∧
    7 / 4 + 43 * (3 : ℚ) / 72 + 1 / 1000 = 2657/750 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_thirteen_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 13) - (1 / 3 : ℚ) ^ (u + 13)
      = 8192/1594323 * (2 / 3 : ℚ) ^ u - 1/1594323 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage17
