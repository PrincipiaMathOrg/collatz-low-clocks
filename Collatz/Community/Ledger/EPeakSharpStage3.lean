import Mathlib

/- E_peak sharp stage 3 (lean-a461b7154a56).
Abstract companion to stages 1-2: theta cap expressions are
monotone in G, their G=0 values are exact, and the defect
coefficient satisfies the one-step recurrence. Abstract only:
eps/theta formula, gap-line identification, mu/Gamma/Q(B)
NOT established. -/

namespace EPeakSharpStage3

theorem theta_caps_at_zero :
    43 / 16 + 5 * (0 : ℚ) / 16 + 26 / 10000 = 26901 / 10000 ∧
    17 / 8 + 2 * (0 : ℚ) / 3 + 1 / 1000 = 2126 / 1000 ∧
    7 / 4 + 43 * (0 : ℚ) / 72 + 1 / 1000 = 1751 / 1000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem theta_caps_mono {G1 G2 : ℚ} (h : G1 ≤ G2) :
    43 / 16 + 5 * G1 / 16 + 26 / 10000 ≤ 43 / 16 + 5 * G2 / 16 + 26 / 10000 ∧
    17 / 8 + 2 * G1 / 3 + 1 / 1000 ≤ 17 / 8 + 2 * G2 / 3 + 1 / 1000 ∧
    7 / 4 + 43 * G1 / 72 + 1 / 1000 ≤ 7 / 4 + 43 * G2 / 72 + 1 / 1000 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem d_succ (u : ℕ) :
    (2 / 3 : ℚ) ^ (u + 1) - (1 / 3 : ℚ) ^ (u + 1)
      = 2 / 3 * (2 / 3 : ℚ) ^ u - 1 / 3 * (1 / 3 : ℚ) ^ u := by
  rw [pow_succ, pow_succ]
  ring

end EPeakSharpStage3
