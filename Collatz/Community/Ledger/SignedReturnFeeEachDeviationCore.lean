import Collatz.Community.Ledger.SignedReturnFeeMeanDeviationCore

/- Seven signed returns (lean-fd9633cc5392) staged
   slice. Each-deviation layer: every fee deviation
   from cheapest and below dearest within spread.
   NOT established: jet lift, calledZ, fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeEachDeviationCore

open CollatzConjecture.SignedReturnFeeSpreadCore

theorem seven_fee_each_deviation {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      ∀ k ∈ Finset.range 7,
        0 ≤ fee k - fee i ∧ fee k - fee i ≤ fee j - fee i ∧
        0 ≤ fee j - fee k ∧ fee j - fee k ≤ fee j - fee i := by
  obtain ⟨i, hi, j, hj, -, hmem⟩ :=
    seven_fee_mem_spread (fee := fee)
  refine ⟨i, hi, j, hj, fun k hk => ?_⟩
  have h := hmem k hk
  exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2],
    by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

theorem each_deviation_package {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      ∀ k ∈ Finset.range 7, 0 ≤ fee k - fee i := by
  obtain ⟨i, hi, j, hj, h⟩ :=
    seven_fee_each_deviation (fee := fee)
  exact ⟨i, hi, j, hj, fun k hk => (h k hk).1⟩

end CollatzConjecture.SignedReturnFeeEachDeviationCore
