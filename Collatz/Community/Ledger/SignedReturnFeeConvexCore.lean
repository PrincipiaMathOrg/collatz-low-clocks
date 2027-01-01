import Collatz.Community.Ledger.SignedReturnFeePairCore

/- Seven signed return certificates (lean-fd9633cc5392),
   staged fifteenth slice. Fee-convex layer: any convex
   combination of two fees lies between cheapest and
   dearest fees. NOT established: jet lift, calledZ,
   original fees, mu. Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeConvexCore

open CollatzConjecture.SignedReturnFeeSpreadCore

/-- Convex combination of two fees in range. -/
theorem seven_fee_convex_mem {fee : ℕ → ℚ} {w : ℚ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      ∀ a ∈ Finset.range 7, ∀ b ∈ Finset.range 7,
        fee i ≤ w * fee a + (1 - w) * fee b ∧
        w * fee a + (1 - w) * fee b ≤ fee j := by
  obtain ⟨i, hi, j, hj, -, hmem⟩ :=
    seven_fee_mem_spread (fee := fee)
  refine ⟨i, hi, j, hj, fun a ha b hb => ⟨?_, ?_⟩⟩
  · have h1 := (hmem a ha).1
    have h2 := (hmem b hb).1
    nlinarith [mul_le_mul_of_nonneg_left h1 hw0,
      mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℚ) ≤ 1 - w)]
  · have h1 := (hmem a ha).2
    have h2 := (hmem b hb).2
    nlinarith [mul_le_mul_of_nonneg_left h1 hw0,
      mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℚ) ≤ 1 - w)]

/-- Package: convex combination in range. -/
theorem convex_package {fee : ℕ → ℚ} {w : ℚ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      ∀ a ∈ Finset.range 7, ∀ b ∈ Finset.range 7,
        fee i ≤ w * fee a + (1 - w) * fee b := by
  obtain ⟨i, hi, j, hj, h⟩ :=
    seven_fee_convex_mem hw0 hw1
  exact ⟨i, hi, j, hj,
    fun a ha b hb => (h a ha b hb).1⟩

end CollatzConjecture.SignedReturnFeeConvexCore
