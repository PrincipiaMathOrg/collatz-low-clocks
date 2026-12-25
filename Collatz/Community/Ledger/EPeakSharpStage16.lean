import Mathlib

/- E_peak sharp stage 16 (lean-a461b7154a56).
Abstract companion: defect coefficient exact values at
exponents 23 and 24, theta cap values at G = 11/4, and the
twelve-step defect recurrence. Abstract only: eps/theta
formula, gap-line identification, mu/Gamma/Q(B) NOT
established. -/

namespace EPeakSharpStage16

theorem d_values :
    (2 / 3 : ℚ) ^ 23 - (1 / 3 : ℚ) ^ 23 = 8388607/94143178827 ∧
    (2 / 3 : ℚ) ^ 24 - (1 / 3 : ℚ) ^ 24 = 1864135/31381059609 := by
  constructor <;> norm_num

theorem theta_caps_at_eleven_quarter :
    43 / 16 + 5 * (11 / 4 : ℚ) / 16 + 26 / 10000 = 141979/40000 ∧
    17 / 8 + 2 * (11 / 4 : ℚ) / 3 + 1 / 1000 = 5939/1500 ∧
    7 / 4 + 43 * (11 / 4 : ℚ) / 72 + 1 / 1000 = 122161/36000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem d_twelve_step (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 12) - (1 / 3 : ℚ) ^ (u + 12)
      = 4096/531441 * (2 / 3 : ℚ) ^ u - 1/531441 * (1 / 3 : ℚ) ^ u := by
  rw [pow_add, pow_add]
  ring

end EPeakSharpStage16
