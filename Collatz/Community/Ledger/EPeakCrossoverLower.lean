import Mathlib

/-!
# E_peak crossover lower bound (abstract core)

From the decomposition `dc = h/D + 3T/4 + main*B + T*h/(2D)` with
`h, T, D, main > 0` and the `-B` bound
`-B <= r/3 + 2K/3 + 15e/2` (exact factorisation in the source note,
taken here as an explicit hypothesis), `dc` is at least
`-main*(r/3 + 2K/3 + 15e/2)`, and at least `-main*(r/3 + 2K/3)`
under the `j >= 8` offset `main*15e/2 <= h/D`.
The analytic-range constants for `s >= 25` and `delta >= 6` are
below `1/15000` (exact-verified in rational arithmetic before
drafting), and `-1/15000 <= dc <= 1/(4Uc)` gives the consumer
window `4 - 1/5625 <= 4 + (8/3)dc <= 4 + 2/(3Uc)`.

Scope: the decomposition, `-B` factorisation bound, main-term
bounds, and the finite exact range `s = 16..24, delta = 2..5`
are explicit consumer hypotheses, not proved here. The sharper
`-1/20480` constant is a separate part and is not claimed.
No census/gamma/persistence claim.
-/

namespace EPeakCrossoverLower

/-- Lower bound from the decomposition and the `-B` bound. -/
theorem dc_ge {dc h T D main B r K e : ℝ}
    (hdc : dc = h / D + 3 * T / 4 + main * B + T * h / (2 * D))
    (hh : 0 < h) (hT : 0 < T) (hD : 0 < D) (hmain : 0 < main)
    (hB : -B ≤ r / 3 + 2 * K / 3 + 15 * e / 2) :
    -main * (r / 3 + 2 * K / 3 + 15 * e / 2) ≤ dc := by
  have h1 : 0 ≤ h / D := by positivity
  have h2 : 0 ≤ T * h / (2 * D) := by positivity
  have h3 : -main * (r / 3 + 2 * K / 3 + 15 * e / 2) ≤ main * B := by
    have := mul_le_mul_of_nonneg_left hB hmain.le
    linarith [this]
  rw [hdc]
  linarith

/-- `j >= 8` offset variant: the `15e/2` term is absorbed by `h/D`. -/
theorem dc_ge_offset {dc h T D main B r K e : ℝ}
    (hdc : dc = h / D + 3 * T / 4 + main * B + T * h / (2 * D))
    (hh : 0 < h) (hT : 0 < T) (hD : 0 < D) (hmain : 0 < main)
    (hB : -B ≤ r / 3 + 2 * K / 3 + 15 * e / 2)
    (hoff : main * (15 * e / 2) ≤ h / D) :
    -main * (r / 3 + 2 * K / 3) ≤ dc := by
  have h2 : 0 ≤ T * h / (2 * D) := by positivity
  have h3 : -main * (r / 3 + 2 * K / 3 + 15 * e / 2) ≤ main * B := by
    have := mul_le_mul_of_nonneg_left hB hmain.le
    linarith [this]
  rw [hdc]
  have h4 : main * (r / 3 + 2 * K / 3 + 15 * e / 2)
      = main * (r / 3 + 2 * K / 3) + main * (15 * e / 2) := by ring
  linarith [h2, h3, hoff, h4.le]

/-- Analytic range `s >= 25`: the coefficient bound is below
`1/15000` in exact rational arithmetic. -/
theorem analytic_s25 {dc : ℝ}
    (h : -((1 / 48 + 4 / 243 + 15 / 4 * 8 * (2 / 3 : ℝ) ^ 16)
      * (3 / 4 : ℝ) ^ 25) ≤ dc) :
    -1 / 15000 ≤ dc := by
  have hconst : (1 / 48 + 4 / 243 + 15 / 4 * 8 * (2 / 3 : ℝ) ^ 16)
      * (3 / 4 : ℝ) ^ 25 ≤ 1 / 15000 := by norm_num
  linarith

/-- Analytic range `delta >= 6, s >= 16`: the coefficient bound is
below `1/15000` in exact rational arithmetic. -/
theorem analytic_delta6 {dc : ℝ}
    (h : -((3 / 4 : ℝ) ^ 16 / (12 * 64)
      + 16 / 243 * (3 / 4 : ℝ) ^ 16 / 64
      + 15 / 2 * (3 / 4 : ℝ) ^ 16 * (1 / 2) * (1 / 2)
        * (2 / 3 : ℝ) ^ 16) ≤ dc) :
    -1 / 15000 ≤ dc := by
  have hconst : (3 / 4 : ℝ) ^ 16 / (12 * 64)
      + 16 / 243 * (3 / 4 : ℝ) ^ 16 / 64
      + 15 / 2 * (3 / 4 : ℝ) ^ 16 * (1 / 2) * (1 / 2)
        * (2 / 3 : ℝ) ^ 16 ≤ 1 / 15000 := by norm_num
  linarith

/-- Consumer window for `q* = 4 + (8/3)dc`. -/
theorem qstar_window {dc Uc : ℝ} (hUc : 0 < Uc)
    (hlo : -1 / 15000 ≤ dc) (hhi : dc ≤ 1 / (4 * Uc)) :
    4 - 1 / 5625 ≤ 4 + 8 / 3 * dc ∧ 4 + 8 / 3 * dc ≤ 4 + 2 / (3 * Uc) := by
  constructor
  · linarith
  · have h1 : 8 / 3 * dc ≤ 8 / 3 * (1 / (4 * Uc)) := by
      apply mul_le_mul_of_nonneg_left hhi
      norm_num
    have h2 : 8 / 3 * (1 / (4 * Uc)) = 2 / (3 * Uc) := by
      field_simp
      ring
    linarith [h1, h2.le]

end EPeakCrossoverLower
