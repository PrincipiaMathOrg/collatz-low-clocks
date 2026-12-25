import Mathlib

/- E_peak sharp stage 15 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 21 and 22, theta cap values at G = 5/2, and the
eleven-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage15

theorem d_values :
    (2 / 3 : ℚ) ^ 21 - (1 / 3 : ℚ) ^ 21 = 2097151 / 10460353203 ∧
    (2 / 3 : ℚ) ^ 22 - (1 / 3 : ℚ) ^ 22 = 1398101 / 10460353203 := by
  constructor <;> norm_num

theorem theta_caps_at_five_half :
    43 / 16 + 5 * (5 / 2 : ℚ) / 16 + 26 / 10000 = 69427 / 20000 ∧
    17 / 8 + 2 * (5 / 2 : ℚ) / 3 + 1 / 1000 = 5689 / 1500 ∧
    7 / 4 + 43 * (5 / 2 : ℚ) / 72 + 1 / 1000 = 58393 / 18000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_eleven_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 11) - (1 / 3 : ℚ) ^ (u + 11)
      = 2048 / 177147 * (2 / 3 : ℚ) ^ u - 1 / 177147 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage15
