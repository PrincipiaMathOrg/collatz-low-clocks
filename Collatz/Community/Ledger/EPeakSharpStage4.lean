import Mathlib

/- E_peak sharp stage 4 (lean-a461b7154a56).
Abstract companion to stages 1-3: defect coefficient is
strictly positive at every positive exponent, theta caps are
strictly monotone in G, and the two cap gaps are exact linear
functions of G. Abstract only: eps/theta formula, gap-line
identification, mu/Gamma/Q(B) NOT established. -/

namespace EPeakSharpStage4

theorem d_pos_succ (u : ℕ) :
    0 < (2 / 3 : ℚ) ^ (u + 1) - (1 / 3 : ℚ) ^ (u + 1) := by
  have hle : ∀ k : ℕ, (1 / 3 : ℚ) ^ k ≤ (2 / 3 : ℚ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, pow_succ]
      have h1 : (0 : ℚ) ≤ (1 / 3 : ℚ) ^ k := le_of_lt (pow_pos (by norm_num) k)
      have h2 : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ k := le_of_lt (pow_pos (by norm_num) k)
      linarith [ih, h1, h2]
  rw [pow_succ, pow_succ]
  have hk := hle u
  have hpos : (0 : ℚ) < (2 / 3 : ℚ) ^ u := pow_pos (by norm_num) u
  have hpos1 : (0 : ℚ) < (1 / 3 : ℚ) ^ u := pow_pos (by norm_num) u
  linarith [hk, hpos, hpos1]

theorem theta_caps_strict_mono {G1 G2 : ℚ} (h : G1 < G2) :
    43 / 16 + 5 * G1 / 16 + 26 / 10000 < 43 / 16 + 5 * G2 / 16 + 26 / 10000 ∧
    17 / 8 + 2 * G1 / 3 + 1 / 1000 < 17 / 8 + 2 * G2 / 3 + 1 / 1000 ∧
    7 / 4 + 43 * G1 / 72 + 1 / 1000 < 7 / 4 + 43 * G2 / 72 + 1 / 1000 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem theta_cap_gaps (G : ℚ) :
    (43 / 16 + 5 * G / 16 + 26 / 10000)
      - (17 / 8 + 2 * G / 3 + 1 / 1000) = 9 / 16 + 1 / 625 - 17 * G / 48 ∧
    (17 / 8 + 2 * G / 3 + 1 / 1000)
      - (7 / 4 + 43 * G / 72 + 1 / 1000) = 3 / 8 + 5 * G / 72 := by
  constructor <;> ring

end EPeakSharpStage4
