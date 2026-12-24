import Mathlib

/- E_peak sharp stage 13 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 17 and 18, theta cap values at G = 2, and the
nine-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage13

theorem d_values :
    (2 / 3 : ℚ) ^ 17 - (1 / 3 : ℚ) ^ 17 = 131071 / 129140163 ∧
    (2 / 3 : ℚ) ^ 18 - (1 / 3 : ℚ) ^ 18 = 9709 / 14348907 := by
  constructor <;> norm_num

theorem theta_caps_at_two :
    43 / 16 + 5 * (2 : ℚ) / 16 + 26 / 10000 = 33151 / 10000 ∧
    17 / 8 + 2 * (2 : ℚ) / 3 + 1 / 1000 = 5189 / 1500 ∧
    7 / 4 + 43 * (2 : ℚ) / 72 + 1 / 1000 = 26509 / 9000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_nine_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 9) - (1 / 3 : ℚ) ^ (u + 9)
      = 512 / 19683 * (2 / 3 : ℚ) ^ u - 1 / 19683 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage13
