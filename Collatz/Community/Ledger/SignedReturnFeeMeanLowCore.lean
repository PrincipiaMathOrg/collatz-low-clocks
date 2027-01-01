import Collatz.Community.Ledger.SignedReturnFeeSumHighCore

/- Staged slice (lean-fd9633cc5392): cheapest fee at most mean.
   NOT established: jet lift, calledZ, original fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeMeanLowCore
open CollatzConjecture.SignedReturnFeeSpreadCore
theorem seven_fee_mean_low {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7,
    fee i ≤ (∑ k ∈ Finset.range 7, fee k) / 7 := by
  obtain ⟨i, hi, h⟩ := CollatzConjecture.SignedReturnFeeSumLowCore.seven_fee_sum_low (fee := fee)
  exact ⟨i, hi, by linarith⟩
theorem mean_low_package {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7,
    fee i ≤ (∑ k ∈ Finset.range 7, fee k) / 7 := seven_fee_mean_low
end CollatzConjecture.SignedReturnFeeMeanLowCore
