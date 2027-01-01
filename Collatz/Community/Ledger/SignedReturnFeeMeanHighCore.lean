import Collatz.Community.Ledger.SignedReturnFeeMeanLowCore

/- Staged slice (lean-fd9633cc5392): mean at most dearest fee.
   NOT established: jet lift, calledZ, original fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeMeanHighCore
open CollatzConjecture.SignedReturnFeeSpreadCore
theorem seven_fee_mean_high {fee : ℕ → ℚ} : ∃ j ∈ Finset.range 7,
    (∑ k ∈ Finset.range 7, fee k) / 7 ≤ fee j := by
  obtain ⟨j, hj, h⟩ := CollatzConjecture.SignedReturnFeeSumHighCore.seven_fee_sum_high (fee := fee)
  exact ⟨j, hj, by linarith⟩
theorem mean_high_package {fee : ℕ → ℚ} : ∃ j ∈ Finset.range 7,
    (∑ k ∈ Finset.range 7, fee k) / 7 ≤ fee j := seven_fee_mean_high
end CollatzConjecture.SignedReturnFeeMeanHighCore
