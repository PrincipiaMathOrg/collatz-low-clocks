import Collatz.Community.Ledger.SignedReturnExtremalCore

/- Seven signed return certificates (lean-fd9633cc5392), staged
   ninth slice. Fee-extremal layer over the landed extremal
   core: among seven fees, a cheapest and a dearest fee are
   attained, and the fee average lies between them. NOT
   established here: the jet lift in situ, calledZ source
   proofs, original fees, or mu = log_6 B + O(1).
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeExtremalCore

open CollatzConjecture.SignedReturnOrderCore

/-- A cheapest of the seven fees is attained. -/
theorem seven_fee_min_attained {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∀ j ∈ Finset.range 7,
      fee i ≤ fee j := by
  obtain ⟨i, hi, hmin⟩ :=
    Finset.exists_min_image (Finset.range 7) fee ⟨0, by simp⟩
  exact ⟨i, hi, hmin⟩

/-- A dearest of the seven fees is attained. -/
theorem seven_fee_max_attained {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∀ j ∈ Finset.range 7,
      fee j ≤ fee i := by
  obtain ⟨i, hi, hmax⟩ :=
    Finset.exists_max_image (Finset.range 7) fee ⟨0, by simp⟩
  exact ⟨i, hi, hmax⟩

/-- Fee average lies between cheapest and dearest fees. -/
theorem seven_fee_average_sandwich {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      fee i ≤ (∑ k ∈ Finset.range 7, fee k) / 7 ∧
      (∑ k ∈ Finset.range 7, fee k) / 7 ≤ fee j := by
  obtain ⟨i, hi, hmin⟩ := seven_fee_min_attained (fee := fee)
  obtain ⟨j, hj, hmax⟩ := seven_fee_max_attained (fee := fee)
  refine ⟨i, hi, j, hj, ?_, ?_⟩
  · have hsum : 7 * fee i ≤ ∑ k ∈ Finset.range 7, fee k := by
      calc 7 * fee i = ∑ _k ∈ Finset.range 7, fee i := by
            rw [Finset.sum_const, Finset.card_range]
            simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range 7, fee k :=
            Finset.sum_le_sum (fun k hk => hmin k hk)
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 7)]
    linarith
  · have hsum : ∑ k ∈ Finset.range 7, fee k ≤ 7 * fee j :=
      (seven_fee_average (B := fee j)
        (fun k hk => hmax k hk)).1
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 7)]
    linarith

end CollatzConjecture.SignedReturnFeeExtremalCore
