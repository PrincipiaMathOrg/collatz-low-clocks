import Collatz.Community.Ledger.SignedReturnFeeSumLowCore

/- Staged slice (lean-fd9633cc5392): seven dearest bound fee sum above.
   NOT established: jet lift, calledZ, original fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeSumHighCore
open CollatzConjecture.SignedReturnFeeSpreadCore
theorem seven_fee_sum_high {fee : ℕ → ℚ} : ∃ j ∈ Finset.range 7,
    (∑ k ∈ Finset.range 7, fee k) ≤ 7 * fee j := by
  obtain ⟨i, hi, j, hj, -, h⟩ := seven_fee_mem_spread (fee := fee)
  refine ⟨j, hj, ?_⟩
  have hsum : (∑ k ∈ Finset.range 7, fee k) ≤ ∑ _k ∈ Finset.range 7, fee j :=
    Finset.sum_le_sum (fun k hk => (h k hk).2)
  simpa using hsum
theorem sum_high_package {fee : ℕ → ℚ} : ∃ j ∈ Finset.range 7,
    (∑ k ∈ Finset.range 7, fee k) ≤ 7 * fee j := seven_fee_sum_high
end CollatzConjecture.SignedReturnFeeSumHighCore
