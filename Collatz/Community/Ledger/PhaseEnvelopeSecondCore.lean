import Mathlib

/- Finite-digit phase-envelope obstruction, second staged
slice (part lean-54ee176257b6), deepening the landed
PhaseEnvelopeCore remainder.

New here: the envelope ratio `p / (2 - p)` is strictly
increasing on `(0, 1/4]`, equals `1 / 7` exactly at
`p = 1 / 4` (so the `1 / 7` bound is sharp), the envelope
`(p / (2 - p)) ^ L / 2` tends to zero as `L` grows for
every `p in (0, 1/4]`, the geometric tail `(1 - p) ^ L`
tends to zero, and a quantitative supersolution bound:
`(1 + c) * I <= J` with `J <= I + eps` forces `c * I <= eps`,
so an approximate supersolution with `I > 0` needs
`eps >= c * I > 0` - no exact nonzero supersolution.

NOT established here: the operator on `(Z / 3^s)^x`, the
resolvent identity, the primitive Fourier norm lower
bound, fiber orthogonality, or any transfer to
noDivergentOrbit or noNontrivialCycle.  Collatz is not
proved. -/

namespace CollatzConjecture.PhaseEnvelopeSecondCore

/-- Envelope ratio is strictly increasing on `(0, 1/4]`. -/
theorem ratio_strictMono {p q : ℝ} (hp : 0 < p) (hq : q ≤ 1 / 4)
    (hpq : p < q) :
    p / (2 - p) < q / (2 - q) := by
  have h1 : (0 : ℝ) < 2 - p := by linarith
  have h2 : (0 : ℝ) < 2 - q := by linarith
  rw [div_lt_iff₀ h1, div_mul_eq_mul_div, lt_div_iff₀ h2]
  nlinarith

/-- The `1 / 7` envelope bound is sharp: equality holds
exactly at `p = 1 / 4`. -/
theorem ratio_eq_seventh_iff {p : ℝ} (hp : p ≤ 1 / 4) :
    p / (2 - p) = 1 / 7 ↔ p = 1 / 4 := by
  have h1 : (0 : ℝ) < 2 - p := by linarith
  constructor
  · intro h
    rw [div_eq_iff (ne_of_gt h1)] at h
    linarith
  · intro h
    rw [h]
    norm_num

/-- Envelope tends to zero at large level, every
`p in (0, 1/4]`. -/
theorem envelope_tendsto_zero {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) :
    Filter.Tendsto (fun L : ℕ => (p / (2 - p)) ^ L / 2)
      Filter.atTop (nhds 0) := by
  have hr0 : (0 : ℝ) ≤ p / (2 - p) := by
    apply div_nonneg (le_of_lt hp0)
    linarith
  have hr1 : p / (2 - p) < 1 := by
    rw [div_lt_one (by linarith : (0 : ℝ) < 2 - p)]
    linarith
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have h2 := h.div_const (2 : ℝ)
  simpa using h2

/-- Geometric tail tends to zero, every `p in (0, 1/4]`. -/
theorem tail_tendsto_zero {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) :
    Filter.Tendsto (fun L : ℕ => (1 - p) ^ L)
      Filter.atTop (nhds 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_lt_one <;> linarith

/-- Quantitative supersolution bound: `(1 + c) * I <= J`
and `J <= I + eps` force `c * I <= eps`, for all
`c I J eps`. -/
theorem supersolution_quantitative {c I J eps : ℝ}
    (h1 : (1 + c) * I ≤ J) (h2 : J ≤ I + eps) :
    c * I ≤ eps := by
  nlinarith

/-- Hence an approximate supersolution with `c > 0`,
`I > 0` needs a strictly positive error `eps`. -/
theorem approx_supersolution_needs_error {c I J eps : ℝ}
    (hc : 0 < c) (hI : 0 < I)
    (h1 : (1 + c) * I ≤ J) (h2 : J ≤ I + eps) :
    0 < eps := by
  have h := supersolution_quantitative h1 h2
  have : 0 < c * I := mul_pos hc hI
  linarith

/-- Envelope ratio at the endpoint, exact value. -/
theorem ratio_at_quarter :
    (1 / 4 : ℝ) / (2 - 1 / 4) = 1 / 7 := by norm_num

end CollatzConjecture.PhaseEnvelopeSecondCore
