import Mathlib
import Collatz.Community.Ledger.SharpExponentSixthCore

/- Sharp exponent -2, seventh staged slice
(part lean-f80aa8d3b880). Staged-remainder claiming
under clean-pool exhaustion disclosed; no buyer claim.

Tripling and dyadic scaling of the upper envelope,
variance factor strict below quarter off centre,
exact lower-to-upper envelope ratio, and gap at
exponential scale.

NOT established: WalletPoleGainTree.quadratic,
WalletGlobal1792, physical identification, transfer
to either open step. Collatz is not proved. -/

namespace CollatzConjecture.SharpExponentSeventhCore

open CollatzConjecture.SharpExponentCore
open CollatzConjecture.SharpExponentFifthCore
open CollatzConjecture.SharpExponentSixthCore

/-- Tripling the scale divides the upper envelope
by nine exactly. -/
theorem upper_envelope_triple {C G : ℝ} (hG : G ≠ 0) :
    C / (3 * G) ^ 2 = (C / G ^ 2) / 9 := by
  field_simp
  ring

/-- Dyadic scaling: scaling by `2^k` divides the
upper envelope by `4^k` exactly. -/
theorem upper_envelope_dyadic {C G : ℝ} (hG : G ≠ 0)
    (k : ℕ) :
    C / ((2 : ℝ) ^ k * G) ^ 2 = (C / G ^ 2) / 4 ^ k := by
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    calc (4 : ℝ) ^ k = ((2 : ℝ) ^ 2) ^ k := by norm_num
      _ = ((2 : ℝ) ^ k) ^ 2 := by
        rw [← pow_mul, ← pow_mul, mul_comm]
  rw [mul_pow, h4]
  field_simp

/-- Variance factor is strictly below quarter off
centre. -/
theorem variance_lt_quarter_of_ne {μ : ℝ}
    (hμ : μ ≠ 1 / 2) :
    μ * (1 - μ) < 1 / 4 := by
  have hsq : (0 : ℝ) < (μ - 1 / 2) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hμ)
  nlinarith

/-- Exact lower-to-upper envelope ratio at equal
constants. -/
theorem envelope_ratio_exact {c G : ℝ} (hc : c ≠ 0)
    (hG : G ≠ 0) (hl : (1 + Real.log G) ≠ 0) :
    (c / (G ^ 2 * (1 + Real.log G) ^ 2)) / (c / G ^ 2)
      = 1 / (1 + Real.log G) ^ 2 := by
  field_simp

/-- At exponential scale `G = exp k`, the envelope
gap factor is exactly `1 - 1/(1+k)^2` of the upper
envelope. -/
theorem envelope_gap_exp {c : ℝ} (k : ℕ) :
    c / (Real.exp k) ^ 2
        - c / ((Real.exp k) ^ 2 * (1 + (k : ℝ)) ^ 2)
      = c / (Real.exp k) ^ 2
        * (1 - 1 / (1 + (k : ℝ)) ^ 2) := by
  have hG : Real.exp (k : ℝ) ≠ 0 := Real.exp_ne_zero _
  have hl : (1 + (k : ℝ)) ≠ 0 := by positivity
  have h := envelope_gap_exact (c := c)
    (G := Real.exp k) hG (by
      rwa [Real.log_exp] )
  rwa [Real.log_exp] at h

end CollatzConjecture.SharpExponentSeventhCore
