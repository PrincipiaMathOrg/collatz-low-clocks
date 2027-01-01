import Collatz.Community.Ledger.SignedReturnFeeMidWidthCore

/- Staged slice (lean-fd9633cc5392): midpoint lies in attained spread.
   NOT established: jet lift, calledZ, original fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeMidMemCore
open CollatzConjecture.SignedReturnFeeSpreadCore
theorem seven_fee_mid_mem {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
    fee i ≤ (fee i + fee j) / 2 ∧ (fee i + fee j) / 2 ≤ fee j := by
  obtain ⟨i, hi, j, hj, hle, -⟩ := seven_fee_mem_spread (fee := fee)
  exact ⟨i, hi, j, hj, by linarith, by linarith⟩
theorem mid_mem_package {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
    fee i ≤ (fee i + fee j) / 2 := by
  obtain ⟨i, hi, j, hj, h, -⟩ := seven_fee_mid_mem (fee := fee); exact ⟨i, hi, j, hj, h⟩
end CollatzConjecture.SignedReturnFeeMidMemCore
