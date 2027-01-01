import Mathlib
import Collatz.Community.Ledger.BulkCounts

/-!
# Bulk Hellinger identity in `count01` form

Bulk ratio assembly, per-pair step: under the bulk condition
`ones w' + 1 = ones w` the mismatch count is `2 * count01 + 1`
(landed `mismatch_eq_two_mul_count01_add_one`), so the Hellinger
weight `sqrt (mu b w * mu b w')` equals
`pairProb b w w' * (R b * (R b ^ 2) ^ count01 w w')` (landed
`sqrt_mu_mul`), and also `mu b w * sqrt ((1 - b) / b)` (landed
`pairProb_mul_R_pow`).  Summing over the bulk family and the ratio
estimate remain paper-only.
-/

namespace TiltWeight

/-- Bulk Hellinger weight in `count01` form. -/
theorem sqrt_mu_mul_bulk {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {w w' : List Bool} (hlen : w.length = w'.length)
    (hones : ones w' + 1 = ones w) :
    Real.sqrt (mu b w * mu b w') =
      pairProb b w w' * (R b * (R b ^ 2) ^ count01 w w') := by
  rw [sqrt_mu_mul hb0.le hb1.le hlen,
    mismatch_eq_two_mul_count01_add_one hlen hones, pow_add, pow_one,
    ← pow_mul]
  ring

/-- Bulk Hellinger weight as `mu b w * sqrt ((1 - b) / b)`. -/
theorem sqrt_mu_mul_bulk' {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {w w' : List Bool} (hlen : w.length = w'.length)
    (hones : ones w' + 1 = ones w) :
    Real.sqrt (mu b w * mu b w') =
      mu b w * Real.sqrt ((1 - b) / b) := by
  rw [sqrt_mu_mul hb0.le hb1.le hlen]
  exact pairProb_mul_R_pow hb0 hb1 hlen hones

end TiltWeight
