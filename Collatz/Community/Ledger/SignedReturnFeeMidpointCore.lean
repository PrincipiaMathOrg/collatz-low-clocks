import Collatz.Community.Ledger.SignedReturnFeeRangeCore

/- Seven signed return certificates (lean-fd9633cc5392),
   staged thirteenth slice. Fee-midpoint layer: the
   midpoint of cheapest and dearest fees lies between
   them, and every fee is within half-spread of it in
   doubled form. NOT established: jet lift, calledZ,
   original fees, mu identification. Collatz not proved. -/

namespace CollatzConjecture.SignedReturnFeeMidpointCore

open CollatzConjecture.SignedReturnFeeSpreadCore

/-- Midpoint of extreme fees lies between them. -/
theorem seven_fee_midpoint_between {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      fee i ≤ (fee i + fee j) / 2 ∧
      (fee i + fee j) / 2 ≤ fee j := by
  obtain ⟨i, hi, j, hj, hle, -⟩ :=
    seven_fee_mem_spread (fee := fee)
  exact ⟨i, hi, j, hj, by linarith, by linarith⟩

/-- Every fee within half-spread of midpoint, doubled. -/
theorem seven_fee_near_midpoint {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      ∀ k ∈ Finset.range 7,
        2 * fee k - (fee i + fee j) ≤ fee j - fee i ∧
        (fee i + fee j) - 2 * fee k ≤ fee j - fee i := by
  obtain ⟨i, hi, j, hj, -, hmem⟩ :=
    seven_fee_mem_spread (fee := fee)
  refine ⟨i, hi, j, hj, fun k hk => ⟨?_, ?_⟩⟩ <;>
    have h1 := (hmem k hk).1 <;>
    have h2 := (hmem k hk).2 <;> linarith

/-- Package: midpoint between extremes. -/
theorem midpoint_package {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      fee i ≤ (fee i + fee j) / 2 ∧
      (fee i + fee j) / 2 ≤ fee j :=
  seven_fee_midpoint_between

end CollatzConjecture.SignedReturnFeeMidpointCore
