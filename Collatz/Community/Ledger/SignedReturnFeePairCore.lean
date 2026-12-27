import Collatz.Community.Ledger.SignedReturnFeeMidpointCore

/- Seven signed return certificates (lean-fd9633cc5392),
   staged fourteenth slice. Fee-pair layer: every pair
   difference is at most the attained spread, in both
   directions. NOT established: jet lift, calledZ,
   original fees, mu identification. Collatz not proved. -/

namespace CollatzConjecture.SignedReturnFeePairCore

open CollatzConjecture.SignedReturnFeeSpreadCore

/-- Every pair difference at most spread. -/
theorem seven_fee_pair_le_spread {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      ∀ a ∈ Finset.range 7, ∀ b ∈ Finset.range 7,
        fee a - fee b ≤ fee j - fee i := by
  obtain ⟨i, hi, j, hj, -, hmem⟩ :=
    seven_fee_mem_spread (fee := fee)
  refine ⟨i, hi, j, hj, fun a ha b hb => ?_⟩
  have h1 := (hmem a ha).2
  have h2 := (hmem b hb).1
  linarith

/-- Absolute pair difference at most spread. -/
theorem seven_fee_pair_abs_le_spread {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      ∀ a ∈ Finset.range 7, ∀ b ∈ Finset.range 7,
        |fee a - fee b| ≤ fee j - fee i := by
  obtain ⟨i, hi, j, hj, -, hmem⟩ :=
    seven_fee_mem_spread (fee := fee)
  refine ⟨i, hi, j, hj, fun a ha b hb => ?_⟩
  have h1 := (hmem a ha).1
  have h2 := (hmem a ha).2
  have h3 := (hmem b hb).1
  have h4 := (hmem b hb).2
  rw [abs_le]; constructor <;> linarith

/-- Package: pair difference bound. -/
theorem pair_package {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      ∀ a ∈ Finset.range 7, ∀ b ∈ Finset.range 7,
        fee a - fee b ≤ fee j - fee i :=
  seven_fee_pair_le_spread

end CollatzConjecture.SignedReturnFeePairCore
