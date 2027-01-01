import Collatz.Community.Ledger.SignedReturnFeeConvexCore

/- Seven signed return certificates (lean-fd9633cc5392),
   staged sixteenth slice. Fee-deviation layer: sum of
   deviations from cheapest fee is nonnegative and at
   most seven times spread. NOT established: jet lift,
   calledZ, original fees, mu. Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeDeviationCore

open CollatzConjecture.SignedReturnFeeSpreadCore

/-- Deviation sum bounds. -/
theorem seven_fee_deviation_sum {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      0 ≤ ∑ k ∈ Finset.range 7, (fee k - fee i) ∧
      ∑ k ∈ Finset.range 7, (fee k - fee i) ≤
        7 * (fee j - fee i) := by
  obtain ⟨i, hi, j, hj, -, hmem⟩ :=
    seven_fee_mem_spread (fee := fee)
  refine ⟨i, hi, j, hj, ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro k hk
    have h := (hmem k hk).1
    linarith
  · calc ∑ k ∈ Finset.range 7, (fee k - fee i)
        ≤ ∑ _k ∈ Finset.range 7, (fee j - fee i) := by
          apply Finset.sum_le_sum
          intro k hk
          have h := (hmem k hk).2
          linarith
    _ = 7 * (fee j - fee i) := by
          rw [Finset.sum_const, Finset.card_range]
          simp [nsmul_eq_mul]

/-- Package: deviation sum nonnegative. -/
theorem deviation_package {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7,
      0 ≤ ∑ k ∈ Finset.range 7, (fee k - fee i) := by
  obtain ⟨i, hi, -, -, h, -⟩ :=
    seven_fee_deviation_sum (fee := fee)
  exact ⟨i, hi, h⟩

end CollatzConjecture.SignedReturnFeeDeviationCore
