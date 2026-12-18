import Mathlib
import Collatz.Community.Ledger.BulkHellinger

/-!
# Bulk family Hellinger sum

Bulk ratio assembly, family step: for a finite family of bulk pairs
(equal length, `ones w' + 1 = ones w`), the total Hellinger weight
is `sqrt ((1 - b) / b)` times the total `mu b w` mass, by the landed
per-pair identity `sqrt_mu_mul_bulk'`.  Estimating the `mu` mass /
ratio remains paper-only.
-/

namespace TiltWeight

/-- Total Hellinger weight of a bulk family. -/
theorem sum_sqrt_mu_bulk {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (S : Finset (List Bool × List Bool))
    (hS : ∀ q ∈ S, q.1.length = q.2.length ∧ ones q.2 + 1 = ones q.1) :
    (∑ q ∈ S, Real.sqrt (mu b q.1 * mu b q.2)) =
      Real.sqrt ((1 - b) / b) * ∑ q ∈ S, mu b q.1 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hlen, hones⟩ := hS q hq
  rw [sqrt_mu_mul_bulk' hb0 hb1 hlen hones]
  ring

end TiltWeight
