import Mathlib

/- E_peak sharp stage 21 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 33 and 34, theta cap values at G = 4, and the
seventeen-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage21

theorem d_values :
    (2 / 3 : ℚ) ^ 33 - (1 / 3 : ℚ) ^ 33 = 8589934591/5559060566555523 ∧
    (2 / 3 : ℚ) ^ 34 - (1 / 3 : ℚ) ^ 34 = 5726623061/5559060566555523 := by
  constructor <;> norm_num

theorem theta_caps_at_four :
    43 / 16 + 5 * (4 : ℚ) / 16 + 26 / 10000 = 39401/10000 ∧
    17 / 8 + 2 * (4 : ℚ) / 3 + 1 / 1000 = 7189/1500 ∧
    7 / 4 + 43 * (4 : ℚ) / 72 + 1 / 1000 = 37259/9000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_seventeen_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 17) - (1 / 3 : ℚ) ^ (u + 17)
      = 131072/129140163 * (2 / 3 : ℚ) ^ u - 1/129140163 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage21
