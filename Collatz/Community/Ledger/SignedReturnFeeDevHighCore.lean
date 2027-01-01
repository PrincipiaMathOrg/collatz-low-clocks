import Collatz.Community.Ledger.SignedReturnFeeDevLowCore

/- Staged slice (lean-fd9633cc5392): fee deviation below dearest bounded by spread.
   NOT established: jet lift, calledZ, original fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeDevHighCore
open CollatzConjecture.SignedReturnFeeSpreadCore
theorem seven_fee_dev_high {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
    ∀ k ∈ Finset.range 7, fee j - fee k ≤ fee j - fee i := by
  obtain ⟨i, hi, j, hj, -, h⟩ := seven_fee_mem_spread (fee := fee)
  exact ⟨i, hi, j, hj, fun k hk => by have := (h k hk).1; linarith⟩
theorem dev_high_package {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
    ∀ k ∈ Finset.range 7, fee j - fee k ≤ fee j - fee i := seven_fee_dev_high
end CollatzConjecture.SignedReturnFeeDevHighCore
