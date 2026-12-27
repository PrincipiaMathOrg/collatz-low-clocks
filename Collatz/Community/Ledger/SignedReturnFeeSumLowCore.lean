import Collatz.Community.Ledger.SignedReturnFeeDevHighCore

/- Staged slice (lean-fd9633cc5392): seven cheapest bound fee sum below.
   NOT established: jet lift, calledZ, original fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeSumLowCore
open CollatzConjecture.SignedReturnFeeSpreadCore
theorem seven_fee_sum_low {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7,
    7 * fee i ≤ ∑ k ∈ Finset.range 7, fee k := by
  obtain ⟨i, hi, j, hj, -, h⟩ := seven_fee_mem_spread (fee := fee)
  refine ⟨i, hi, ?_⟩
  have hsum : ∑ _k ∈ Finset.range 7, fee i ≤ ∑ k ∈ Finset.range 7, fee k :=
    Finset.sum_le_sum (fun k hk => (h k hk).1)
  simpa using hsum
theorem sum_low_package {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7,
    7 * fee i ≤ ∑ k ∈ Finset.range 7, fee k := seven_fee_sum_low
end CollatzConjecture.SignedReturnFeeSumLowCore
