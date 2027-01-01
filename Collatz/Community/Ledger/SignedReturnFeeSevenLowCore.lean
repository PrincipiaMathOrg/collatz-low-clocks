import Collatz.Community.Ledger.SignedReturnFeeMeanSpreadCore

/- Staged slice (lean-fd9633cc5392): seven times cheapest fee at most total.
   NOT established: jet lift, calledZ, original fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeSevenLowCore
theorem seven_fee_seven_low {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7,
    7 * fee i ≤ ∑ k ∈ Finset.range 7, fee k := by
  obtain ⟨i, hi, h⟩ := CollatzConjecture.SignedReturnFeeMeanLowCore.seven_fee_mean_low (fee := fee)
  exact ⟨i, hi, by linarith⟩
end CollatzConjecture.SignedReturnFeeSevenLowCore
