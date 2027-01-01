import Collatz.Community.Ledger.SignedReturnFeeTotalDeviationCore

/- Seven signed returns (lean-fd9633cc5392) staged
   slice. Mean-deviation layer: mean deviation from
   cheapest lies between 0 and spread.
   NOT established: jet lift, calledZ, fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeMeanDeviationCore

theorem seven_fee_mean_deviation {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      0 ≤ (∑ k ∈ Finset.range 7, (fee k - fee i)) / 7 ∧
      (∑ k ∈ Finset.range 7, (fee k - fee i)) / 7 ≤
        fee j - fee i := by
  obtain ⟨i, hi, j, hj, h0, hle⟩ :=
    CollatzConjecture.SignedReturnFeeDeviationCore.seven_fee_deviation_sum
      (fee := fee)
  refine ⟨i, hi, j, hj, by linarith, by linarith⟩

theorem mean_deviation_package {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7,
      0 ≤ (∑ k ∈ Finset.range 7, (fee k - fee i)) / 7 := by
  obtain ⟨i, hi, -, -, h, -⟩ :=
    seven_fee_mean_deviation (fee := fee)
  exact ⟨i, hi, h⟩

end CollatzConjecture.SignedReturnFeeMeanDeviationCore
