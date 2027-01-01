import Mathlib

/- E_peak sharp stage 22 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 35 and 36, theta cap values at G = 17/4, and the
eighteen-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage22

theorem d_values :
    (2 / 3 : ℚ) ^ 35 - (1 / 3 : ℚ) ^ 35 = 34359738367/50031545098999707 ∧
    (2 / 3 : ℚ) ^ 36 - (1 / 3 : ℚ) ^ 36 = 2545165805/5559060566555523 := by
  constructor <;> norm_num

theorem theta_caps_at_17_4 :
    43 / 16 + 5 * (17/4 : ℚ) / 16 + 26 / 10000 = 160729/40000 ∧
    17 / 8 + 2 * (17/4 : ℚ) / 3 + 1 / 1000 = 7439/1500 ∧
    7 / 4 + 43 * (17/4 : ℚ) / 72 + 1 / 1000 = 154411/36000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_eighteen_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 18) - (1 / 3 : ℚ) ^ (u + 18)
      = 262144/387420489 * (2 / 3 : ℚ) ^ u - 1/387420489 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage22
