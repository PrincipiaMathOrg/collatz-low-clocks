import Collatz.Community.Ledger.SignedReturnFeeQuarterCore

/- Staged slice (lean-fd9633cc5392): fee deviation above cheapest bounded by spread.
   NOT established: jet lift, calledZ, original fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeDevLowCore
open CollatzConjecture.SignedReturnFeeSpreadCore
theorem seven_fee_dev_low {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
    ∀ k ∈ Finset.range 7, fee k - fee i ≤ fee j - fee i := by
  obtain ⟨i, hi, j, hj, -, h⟩ := seven_fee_mem_spread (fee := fee)
  exact ⟨i, hi, j, hj, fun k hk => by have := (h k hk).2; linarith⟩
theorem dev_low_package {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
    ∀ k ∈ Finset.range 7, fee k - fee i ≤ fee j - fee i := seven_fee_dev_low
end CollatzConjecture.SignedReturnFeeDevLowCore
