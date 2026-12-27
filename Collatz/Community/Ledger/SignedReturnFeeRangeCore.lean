import Collatz.Community.Ledger.SignedReturnFeeSpreadCore

/- Seven signed return certificates (lean-fd9633cc5392),
   staged twelfth slice. Fee-range layer: every fee's
   excess over the cheapest fee is at most the attained
   spread, and the dearest fee's shortfall below any fee
   is at most the spread. NOT established here: jet lift,
   calledZ, original fees, or mu = log_6 B + O(1).
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeRangeCore

open CollatzConjecture.SignedReturnFeeSpreadCore

/-- Every fee excess over the cheapest is at most spread. -/
theorem seven_fee_excess_le_spread {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      ∀ k ∈ Finset.range 7,
        fee k - fee i ≤ fee j - fee i := by
  obtain ⟨i, hi, j, hj, -, hmem⟩ :=
    seven_fee_mem_spread (fee := fee)
  exact ⟨i, hi, j, hj, fun k hk => by
    have h := (hmem k hk).2
    linarith⟩

/-- Dearest shortfall below any fee is at most spread. -/
theorem seven_fee_shortfall_le_spread {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      ∀ k ∈ Finset.range 7,
        fee j - fee k ≤ fee j - fee i := by
  obtain ⟨i, hi, j, hj, -, hmem⟩ :=
    seven_fee_mem_spread (fee := fee)
  exact ⟨i, hi, j, hj, fun k hk => by
    have h := (hmem k hk).1
    linarith⟩

/-- Package: excess and shortfall range bounds. -/
theorem range_package {fee : ℕ → ℚ} :
    (∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      ∀ k ∈ Finset.range 7,
        fee k - fee i ≤ fee j - fee i) ∧
    (∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      ∀ k ∈ Finset.range 7,
        fee j - fee k ≤ fee j - fee i) :=
  ⟨seven_fee_excess_le_spread,
    seven_fee_shortfall_le_spread⟩

end CollatzConjecture.SignedReturnFeeRangeCore
