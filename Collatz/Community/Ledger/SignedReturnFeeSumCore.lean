import Collatz.Community.Ledger.SignedReturnFeeExtremalCore

/- Seven signed return certificates (lean-fd9633cc5392),
   staged tenth slice. Fee-sum layer over the landed
   fee-extremal core: seven times the cheapest fee bounds
   the fee sum below, seven times the dearest bounds it
   above, and a uniform fee bound gives a sum bound. NOT
   established here: jet lift, calledZ, original fees, or
   mu = log_6 B + O(1). Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeSumCore

open CollatzConjecture.SignedReturnFeeExtremalCore

/-- Fee sum between seven times cheapest and dearest. -/
theorem seven_fee_sum_sandwich {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      7 * fee i ≤ ∑ k ∈ Finset.range 7, fee k ∧
      ∑ k ∈ Finset.range 7, fee k ≤ 7 * fee j := by
  obtain ⟨i, hi, hmin⟩ := seven_fee_min_attained (fee := fee)
  obtain ⟨j, hj, hmax⟩ := seven_fee_max_attained (fee := fee)
  refine ⟨i, hi, j, hj, ?_, ?_⟩
  · calc 7 * fee i = ∑ _k ∈ Finset.range 7, fee i := by
          rw [Finset.sum_const, Finset.card_range]
          simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range 7, fee k :=
          Finset.sum_le_sum (fun k hk => hmin k hk)
  · calc ∑ k ∈ Finset.range 7, fee k
        ≤ ∑ _k ∈ Finset.range 7, fee j :=
          Finset.sum_le_sum (fun k hk => hmax k hk)
    _ = 7 * fee j := by
          rw [Finset.sum_const, Finset.card_range]
          simp [nsmul_eq_mul]

/-- Uniform fee bound gives a fee-sum bound. -/
theorem seven_fee_sum_le {fee : ℕ → ℚ} {B : ℚ}
    (h : ∀ k ∈ Finset.range 7, fee k ≤ B) :
    ∑ k ∈ Finset.range 7, fee k ≤ 7 * B := by
  calc ∑ k ∈ Finset.range 7, fee k
      ≤ ∑ _k ∈ Finset.range 7, B :=
        Finset.sum_le_sum h
  _ = 7 * B := by
        rw [Finset.sum_const, Finset.card_range]
        simp [nsmul_eq_mul]

/-- Uniform fee lower bound gives a fee-sum lower bound. -/
theorem seven_fee_sum_ge {fee : ℕ → ℚ} {b : ℚ}
    (h : ∀ k ∈ Finset.range 7, b ≤ fee k) :
    7 * b ≤ ∑ k ∈ Finset.range 7, fee k := by
  calc 7 * b = ∑ _k ∈ Finset.range 7, b := by
        rw [Finset.sum_const, Finset.card_range]
        simp [nsmul_eq_mul]
  _ ≤ ∑ k ∈ Finset.range 7, fee k :=
        Finset.sum_le_sum h

end CollatzConjecture.SignedReturnFeeSumCore
