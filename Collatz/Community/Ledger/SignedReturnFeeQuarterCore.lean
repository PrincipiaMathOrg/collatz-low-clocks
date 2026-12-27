import Collatz.Community.Ledger.SignedReturnFeeMidMemCore

/- Staged slice (lean-fd9633cc5392): quarter points lie in attained spread.
   NOT established: jet lift, calledZ, original fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeQuarterCore
open CollatzConjecture.SignedReturnFeeSpreadCore
theorem seven_fee_quarter {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
    fee i ≤ (3 * fee i + fee j) / 4 ∧ (fee i + 3 * fee j) / 4 ≤ fee j := by
  obtain ⟨i, hi, j, hj, hle, -⟩ := seven_fee_mem_spread (fee := fee)
  exact ⟨i, hi, j, hj, by linarith, by linarith⟩
theorem quarter_package {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
    fee i ≤ (3 * fee i + fee j) / 4 := by
  obtain ⟨i, hi, j, hj, h, -⟩ := seven_fee_quarter (fee := fee); exact ⟨i, hi, j, hj, h⟩
end CollatzConjecture.SignedReturnFeeQuarterCore
