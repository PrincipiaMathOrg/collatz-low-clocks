import Collatz.Community.Ledger.SignedReturnFeeMeanHighCore

/- Staged slice (lean-fd9633cc5392): cheapest and dearest fees bracket the mean.
   NOT established: jet lift, calledZ, original fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeMeanPairCore
theorem seven_fee_mean_pair {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
    fee i ≤ (∑ k ∈ Finset.range 7, fee k) / 7 ∧ (∑ k ∈ Finset.range 7, fee k) / 7 ≤ fee j := by
  obtain ⟨i, hi, h1⟩ := CollatzConjecture.SignedReturnFeeMeanLowCore.seven_fee_mean_low (fee := fee)
  obtain ⟨j, hj, h2⟩ := CollatzConjecture.SignedReturnFeeMeanHighCore.seven_fee_mean_high (fee := fee)
  exact ⟨i, hi, j, hj, h1, h2⟩
theorem mean_pair_package {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
    fee i ≤ (∑ k ∈ Finset.range 7, fee k) / 7 ∧ (∑ k ∈ Finset.range 7, fee k) / 7 ≤ fee j :=
  seven_fee_mean_pair
end CollatzConjecture.SignedReturnFeeMeanPairCore
