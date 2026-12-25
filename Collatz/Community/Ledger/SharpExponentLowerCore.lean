import Mathlib
import Collatz.Community.Ledger.SharpExponentCore

/- Sharp exponent -2, lower-envelope comparison slice
(part lean-f80aa8d3b880).

The logarithmic lower envelope `c / (G^2 (1 + log G)^2)` dominates
the polynomial comparison `c / (G^2 (1 + G)^2)` for `G >= 1`,
`c >= 0` (since `log G <= G - 1`), and the upper/lower envelopes
are compatible only when `c <= C (1 + log G)^2`.  Also the
collision bound is sharp: the full `(L+1) x (O+1)` grid attains it.

NOT established here: WalletPoleGainTree.quadratic,
WalletGlobal1792, physical one-arm identification, and any
transfer to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.SharpExponentLowerCore

open CollatzConjecture.SharpExponentCore

/-- Lower envelope dominates its polynomial comparison. -/
theorem lower_envelope_ge {c G : ℝ} (hc : 0 ≤ c) (hG : 1 ≤ G) :
    c / (G ^ 2 * (1 + G) ^ 2)
      ≤ c / (G ^ 2 * (1 + Real.log G) ^ 2) := by
  apply div_le_div_of_nonneg_left hc
  · have hlog0 : 0 ≤ Real.log G := Real.log_nonneg hG
    positivity
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sq_le_sq' _ _
    · have hlog : Real.log G ≤ G - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have hlog0 : 0 ≤ Real.log G := Real.log_nonneg hG
      linarith
    · have hlog : Real.log G ≤ G - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      linarith

/-- Envelope compatibility: lower and upper bounds together force
`c <= C (1 + log G)^2` (for `G >= 1`). -/
theorem envelope_compatible {c C G measure : ℝ} (hG : 1 ≤ G)
    (hlower : c / (G ^ 2 * (1 + Real.log G) ^ 2) ≤ measure)
    (hupper : measure ≤ C / G ^ 2) :
    c ≤ C * (1 + Real.log G) ^ 2 := by
  have h1 : c / (G ^ 2 * (1 + Real.log G) ^ 2) ≤ C / G ^ 2 :=
    le_trans hlower hupper
  have hlog0 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hpos : (0:ℝ) < G ^ 2 * (1 + Real.log G) ^ 2 := by positivity
  rw [div_le_iff₀ hpos] at h1
  have hG2 : (0:ℝ) < G ^ 2 := by positivity
  have h3 : C / G ^ 2 * (G ^ 2 * (1 + Real.log G) ^ 2)
      = C * (1 + Real.log G) ^ 2 := by
    field_simp
  rwa [h3] at h1

/-- Collision bound sharpness: the full grid attains `(L+1)(O+1)`. -/
theorem collision_bound_sharp (L O : ℕ) :
    (Finset.range (L + 1) ×ˢ Finset.range (O + 1)).card
      = (L + 1) * (O + 1) := by
  simp

/-- Sanity check at `G = 1`: lower envelope is `c`. -/
theorem example_lower_at_one (c : ℝ) :
    c / ((1:ℝ) ^ 2 * (1 + Real.log 1) ^ 2) = c := by
  simp

end CollatzConjecture.SharpExponentLowerCore
