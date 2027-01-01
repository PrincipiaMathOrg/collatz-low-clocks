import Collatz.Community.Ledger.EPeakDcThresholdsExt322

-- B-ratio even-shift weight bound (abstract core of n-eca83ddb0f).
-- Weights (1/7)(3/4)^|d| with odd shifts vanishing leave even shifts
-- d = 2k with weight (1/7)(9/16)^|k|; the two-sided total is
-- (1/7)(1 + 2 * (9/16)/(7/16)) = 25/49. The B-ratio identity,
-- odd-tau vanishing, |tau| <= 1, and twist-limit existence are
-- caller hypotheses / open, NOT claimed here. Collatz not proved.

namespace CollatzConjecture.BRatioEvenWeightBound

open Finset

/-- One-sided geometric partial sum bound: sum_{k<K} (9/16)^k <= 16/7. -/
theorem geom_partial_le (K : ℕ) :
    ∑ k ∈ range K, (9 / 16 : ℚ) ^ k ≤ 16 / 7 := by
  have h : ∑ k ∈ range K, (9 / 16 : ℚ) ^ k
      = (1 - (9 / 16 : ℚ) ^ K) / (1 - 9 / 16) := by
    rw [geom_sum_eq (by norm_num : (9 / 16 : ℚ) ≠ 1)]
    ring
  rw [h]
  have hpow : (0 : ℚ) ≤ (9 / 16 : ℚ) ^ K := by positivity
  norm_num
  linarith

/-- Two-sided even-shift weight total bound 25/49, finite truncation:
centre weight 1/7 plus both sides (1/7)(9/16)^k for 1 <= k < K. -/
theorem even_weight_truncation_le (K : ℕ) :
    (1 / 7 : ℚ) + 2 * ∑ k ∈ range K, (1 / 7 : ℚ) * (9 / 16 : ℚ) ^ (k + 1)
      ≤ 25 / 49 := by
  have hsum : ∑ k ∈ range K, (1 / 7 : ℚ) * (9 / 16 : ℚ) ^ (k + 1)
      = (1 / 7) * (9 / 16) * ∑ k ∈ range K, (9 / 16 : ℚ) ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ]
    ring
  rw [hsum]
  have h := geom_partial_le K
  have hnn : (0 : ℚ) ≤ ∑ k ∈ range K, (9 / 16 : ℚ) ^ k := by
    apply Finset.sum_nonneg
    intro k _
    positivity
  nlinarith [h, hnn]

/-- Ratio bound interface: if the B-ratio is bounded by the even-shift
weight total (identity + odd vanishing + |tau| <= 1 packaged by the
caller), then B_{s+1}/B_s <= 25/49 at every truncation level. -/
theorem ratio_le_of_weight_bound {ratio : ℚ} (K : ℕ)
    (hratio : ratio ≤ (1 / 7 : ℚ)
      + 2 * ∑ k ∈ range K, (1 / 7 : ℚ) * (9 / 16 : ℚ) ^ (k + 1)) :
    ratio ≤ 25 / 49 :=
  le_trans hratio (even_weight_truncation_le K)

/-- Exact total: (1/7)(1 + 2*(9/16)/(1-9/16)) = 25/49. -/
theorem even_weight_total_exact :
    (1 / 7 : ℚ) * (1 + 2 * ((9 / 16) / (1 - 9 / 16))) = 25 / 49 := by
  norm_num

end CollatzConjecture.BRatioEvenWeightBound
