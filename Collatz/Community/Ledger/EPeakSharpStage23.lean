import Mathlib

/- E_peak sharp stage 23 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 37 and 38, theta cap values at G = 9/2, and the
nineteen-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage23

theorem d_values :
    (2 / 3 : ℚ) ^ 37 - (1 / 3 : ℚ) ^ 37 = 137438953471/450283905890997363 ∧
    (2 / 3 : ℚ) ^ 38 - (1 / 3 : ℚ) ^ 38 = 91625968981/450283905890997363 := by
  constructor <;> norm_num

theorem theta_caps_at_9_2 :
    43 / 16 + 5 * (9/2 : ℚ) / 16 + 26 / 10000 = 81927/20000 ∧
    17 / 8 + 2 * (9/2 : ℚ) / 3 + 1 / 1000 = 2563/500 ∧
    7 / 4 + 43 * (9/2 : ℚ) / 72 + 1 / 1000 = 8877/2000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_nineteen_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 19) - (1 / 3 : ℚ) ^ (u + 19)
      = 524288/1162261467 * (2 / 3 : ℚ) ^ u - 1/1162261467 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage23
