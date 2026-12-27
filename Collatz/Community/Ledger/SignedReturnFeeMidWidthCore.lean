import Collatz.Community.Ledger.SignedReturnFeeWidthCore

/- Seven signed returns (lean-fd9633cc5392) staged
   slice. Mid-width layer: midpoint equidistant
   from cheapest and dearest.
   NOT established: jet lift, calledZ, fees, mu.
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeMidWidthCore

open CollatzConjecture.SignedReturnFeeSpreadCore

theorem seven_fee_mid_width {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      (fee i + fee j) / 2 - fee i = (fee j - fee i) / 2 ∧
      fee j - (fee i + fee j) / 2 = (fee j - fee i) / 2 := by
  obtain ⟨i, hi, j, hj, -, -⟩ :=
    seven_fee_mem_spread (fee := fee)
  exact ⟨i, hi, j, hj, by ring, by ring⟩

theorem mid_width_package {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      (fee i + fee j) / 2 - fee i = (fee j - fee i) / 2 := by
  obtain ⟨i, hi, j, hj, h, -⟩ :=
    seven_fee_mid_width (fee := fee)
  exact ⟨i, hi, j, hj, h⟩

end CollatzConjecture.SignedReturnFeeMidWidthCore
