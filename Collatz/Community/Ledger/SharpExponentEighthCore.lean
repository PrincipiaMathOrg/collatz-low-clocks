import Mathlib
import Collatz.Community.Ledger.SharpExponentSeventhCore

/- Sharp exponent -2, eighth staged slice
(part lean-f80aa8d3b880). Staged-remainder claiming
under clean-pool exhaustion disclosed; no buyer claim.

Quadruple scaling, exact variance defect,
off-centre variance bound, envelope monotonicity,
two-scale sum, and product of envelopes.

NOT established: WalletPoleGainTree.quadratic,
WalletGlobal1792, physical identification, transfer
to either open step. Collatz is not proved. -/

namespace CollatzConjecture.SharpExponentEighthCore

/-- Quadrupling the scale divides the upper
envelope by sixteen exactly. -/
theorem upper_envelope_quadruple {C G : ℝ}
    (hG : G ≠ 0) :
    C / (4 * G) ^ 2 = (C / G ^ 2) / 16 := by
  field_simp
  ring

/-- Exact variance defect from the quarter bound. -/
theorem variance_defect_exact (μ : ℝ) :
    1 / 4 - μ * (1 - μ) = (μ - 1 / 2) ^ 2 := by
  ring

/-- Off centre by at least `d`, the variance factor
is at most `1/4 - d^2`. -/
theorem variance_le_of_off_centre {μ d : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ |μ - 1 / 2|) :
    μ * (1 - μ) ≤ 1 / 4 - d ^ 2 := by
  have h : d ^ 2 ≤ (μ - 1 / 2) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hd0]
    exact hd
  have := variance_defect_exact μ
  linarith

/-- Upper envelope is antitone in the scale. -/
theorem upper_envelope_antitone {C G H : ℝ}
    (hC : 0 ≤ C) (hG : 0 < G) (hGH : G ≤ H) :
    C / H ^ 2 ≤ C / G ^ 2 := by
  apply div_le_div_of_nonneg_left hC (by positivity)
  exact pow_le_pow_left₀ hG.le hGH 2

/-- Two consecutive dyadic scales sum to `5/4` of
the coarser envelope. -/
theorem envelope_two_scales {C G : ℝ} (hG : G ≠ 0) :
    C / G ^ 2 + C / (2 * G) ^ 2
      = 5 / 4 * (C / G ^ 2) := by
  field_simp
  ring

/-- Product of two upper envelopes is an upper
envelope at the product scale. -/
theorem envelope_mul {c d G H : ℝ}
    (hG : G ≠ 0) (hH : H ≠ 0) :
    (c / G ^ 2) * (d / H ^ 2)
      = (c * d) / (G * H) ^ 2 := by
  field_simp

end CollatzConjecture.SharpExponentEighthCore
