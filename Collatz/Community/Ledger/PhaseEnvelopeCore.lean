import Mathlib

/- Finite-digit phase-envelope obstruction, staged abstract core
(part lean-54ee176257b6).

For `p in (0, 1/4]`, `q = 1 - p`: the geometric weights
`p * q^(j-1)` have partial sums `1 - q^L` and tail `q^L`; the
envelope ratio `p / (1 + q) = p / (2 - p) <= 1 / 7`, hence the
Fourier lower envelope `(p / (1 + q))^L / 2` is positive but at
most `(1/7)^L / 2`; and the supersolution interface: if
`(1 + c) * I <= J` with `c > 0` and `J <= I` (the two sides of
the stated integral comparison), then `I <= 0`, so no nonzero
nonnegative finite-digit supersolution exists at that level.
Exact eigenray ratio `576 / 481 > 1`.

NOT established here: the operator `L` on `(Z / 3^s)^x`, the
resolvent identity `(A_s g)(2n) - q (A_s g)(n) = p g(n)`, the
primitive Fourier norm lower bound, fiber orthogonality, the
strict Collatz-Wielandt bound, `lambda_m -> r`, or any transfer
to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.PhaseEnvelopeCore

/-- Geometric partial sum: weights `p * q^j`, `q = 1 - p`,
sum to `1 - q^L` over `j < L`. -/
theorem geom_partial_sum {p : ℝ} (L : ℕ) :
    ∑ j ∈ Finset.range L, p * (1 - p) ^ j = 1 - (1 - p) ^ L := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Envelope ratio bound for `p in (0, 1/4]`. -/
theorem envelope_ratio_le {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4) :
    p / (1 + (1 - p)) ≤ 1 / 7 := by
  have hden : (0 : ℝ) < 1 + (1 - p) := by linarith
  rw [div_le_iff₀ hden]
  linarith

/-- Fourier lower envelope is positive at every finite level. -/
theorem envelope_pos {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4)
    (L : ℕ) : 0 < (p / (1 + (1 - p))) ^ L / 2 := by
  have hden : (0 : ℝ) < 1 + (1 - p) := by linarith
  positivity

/-- Envelope decays at least like `(1/7)^L / 2`. -/
theorem envelope_le {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4)
    (L : ℕ) :
    (p / (1 + (1 - p))) ^ L / 2 ≤ (1 / 7 : ℝ) ^ L / 2 := by
  have hden : (0 : ℝ) < 1 + (1 - p) := by linarith
  have hnn : 0 ≤ p / (1 + (1 - p)) := by positivity
  have h := envelope_ratio_le hp0 hp
  have := pow_le_pow_left₀ hnn h L
  linarith

/-- No nonzero supersolution interface: a strict integral
gain `(1 + c) * I <= J`, `c > 0`, is incompatible with the
supersolution bound `J <= I` unless `I <= 0`. -/
theorem no_nonzero_supersolution {c I J : ℝ} (hc : 0 < c)
    (hgain : (1 + c) * I ≤ J) (hsuper : J ≤ I) : I ≤ 0 := by
  nlinarith [hgain, hsuper, hc]

/-- Exact eigenray ratio exceeds one. -/
theorem eigenray_ratio_gt_one : (1 : ℝ) < 576 / 481 := by
  norm_num

end CollatzConjecture.PhaseEnvelopeCore
