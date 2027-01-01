import Collatz.Community.Ledger.SignedReturnFeeDeviationCore

/- Seven signed returns (lean-fd9633cc5392) staged
   slice. Total-deviation layer: deviations from
   cheapest plus deviations below dearest equal
   seven times spread. NOT established: jet lift,
   calledZ, original fees, mu. Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeTotalDeviationCore

open CollatzConjecture.SignedReturnFeeSpreadCore

theorem seven_fee_total_deviation {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      (∑ k ∈ Finset.range 7, (fee k - fee i)) +
      (∑ k ∈ Finset.range 7, (fee j - fee k)) =
        7 * (fee j - fee i) := by
  obtain ⟨i, hi, j, hj, -, -⟩ :=
    seven_fee_mem_spread (fee := fee)
  refine ⟨i, hi, j, hj, ?_⟩
  rw [← Finset.sum_add_distrib]
  have h : ∀ k ∈ Finset.range 7,
      (fee k - fee i) + (fee j - fee k) = fee j - fee i := by
    intro k _; ring
  rw [Finset.sum_congr rfl h, Finset.sum_const,
    Finset.card_range]
  simp [nsmul_eq_mul]

theorem total_deviation_package {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      (∑ k ∈ Finset.range 7, (fee k - fee i)) +
      (∑ k ∈ Finset.range 7, (fee j - fee k)) =
        7 * (fee j - fee i) :=
  seven_fee_total_deviation

end CollatzConjecture.SignedReturnFeeTotalDeviationCore
