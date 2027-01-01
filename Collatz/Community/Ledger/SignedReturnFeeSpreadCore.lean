import Collatz.Community.Ledger.SignedReturnFeeSumCore

/- Seven signed return certificates (lean-fd9633cc5392),
   staged eleventh slice. Fee-spread layer over the landed
   fee-sum core: every fee lies within the attained
   cheapest-to-dearest spread, the spread is nonnegative,
   and a uniform two-sided fee bound bounds the spread.
   NOT established here: jet lift, calledZ, original fees,
   or mu = log_6 B + O(1). Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnFeeSpreadCore

open CollatzConjecture.SignedReturnFeeExtremalCore

/-- Attained spread contains every fee. -/
theorem seven_fee_mem_spread {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      fee i ≤ fee j ∧
      ∀ k ∈ Finset.range 7,
        fee i ≤ fee k ∧ fee k ≤ fee j := by
  obtain ⟨i, hi, hmin⟩ := seven_fee_min_attained (fee := fee)
  obtain ⟨j, hj, hmax⟩ := seven_fee_max_attained (fee := fee)
  exact ⟨i, hi, j, hj, hmin j hj,
    fun k hk => ⟨hmin k hk, hmax k hk⟩⟩

/-- Fee spread is nonnegative. -/
theorem seven_fee_spread_nonneg {fee : ℕ → ℚ} :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      0 ≤ fee j - fee i := by
  obtain ⟨i, hi, j, hj, hle, -⟩ :=
    seven_fee_mem_spread (fee := fee)
  exact ⟨i, hi, j, hj, by linarith⟩

/-- Uniform two-sided fee bound bounds the spread. -/
theorem seven_fee_spread_le {fee : ℕ → ℚ} {b B : ℚ}
    (hb : ∀ k ∈ Finset.range 7, b ≤ fee k)
    (hB : ∀ k ∈ Finset.range 7, fee k ≤ B) :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      fee j - fee i ≤ B - b := by
  obtain ⟨i, hi, j, hj, -, -⟩ :=
    seven_fee_mem_spread (fee := fee)
  exact ⟨i, hi, j, hj, by
    have h1 := hb i hi
    have h2 := hB j hj
    linarith⟩

/-- Package: spread containment and nonnegativity. -/
theorem spread_package {fee : ℕ → ℚ} :
    (∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      fee i ≤ fee j ∧
      ∀ k ∈ Finset.range 7,
        fee i ≤ fee k ∧ fee k ≤ fee j) ∧
    (∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      0 ≤ fee j - fee i) :=
  ⟨seven_fee_mem_spread, seven_fee_spread_nonneg⟩

end CollatzConjecture.SignedReturnFeeSpreadCore
