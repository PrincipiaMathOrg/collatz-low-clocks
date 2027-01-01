import Collatz.Community.Ledger.SignedReturnFeeEachDeviationCore

/- Seven signed returns (lean-fd9633cc5392) staged
   slice. Width layer: all fees in width interval
   from cheapest. NOT established: jet lift,
   calledZ, fees, mu. Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeWidthCore

open CollatzConjecture.SignedReturnFeeSpreadCore

theorem seven_fee_width {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      fee i ≤ fee j ∧
      ∀ k ∈ Finset.range 7,
        fee k ∈ Set.Icc (fee i) (fee j) := by
  obtain ⟨i, hi, j, hj, hij, hmem⟩ :=
    seven_fee_mem_spread (fee := fee)
  exact ⟨i, hi, j, hj, hij, fun k hk => hmem k hk⟩

theorem width_package {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      fee i ≤ fee j := by
  obtain ⟨i, hi, j, hj, h, -⟩ :=
    seven_fee_width (fee := fee)
  exact ⟨i, hi, j, hj, h⟩

end CollatzConjecture.SignedReturnFeeWidthCore
