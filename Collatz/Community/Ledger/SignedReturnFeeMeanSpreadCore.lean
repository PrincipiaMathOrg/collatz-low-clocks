import Collatz.Community.Ledger.SignedReturnFeeMeanPairCore

/- Staged slice (lean-fd9633cc5392): some fee at most another fee via the mean.
   NOT established: jet lift, calledZ, original fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeMeanSpreadCore
theorem seven_fee_mean_spread {fee : ℕ → ℚ} : ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
    fee i ≤ fee j := by
  obtain ⟨i, hi, j, hj, h1, h2⟩ := CollatzConjecture.SignedReturnFeeMeanPairCore.seven_fee_mean_pair (fee := fee)
  exact ⟨i, hi, j, hj, le_trans h1 h2⟩
end CollatzConjecture.SignedReturnFeeMeanSpreadCore
