import Mathlib

/-!
# Two-level cycles: the weight sum behind `M (1 - e^{-Λ}) ≤ (3K+1)/12` (part 29, §1)

n-87a4d9ef0f unrolls one lap ending at the maximum `M` of `z_i = 2^{-h_i - j/K} x_i`. The forcing
weights are at most `2^{-j/K}/3` over distinct ranks `j < K`, and it uses
`2^{-j/K} ≤ 1 - j/(2K)`. Here: the chord bound `2^{-x} ≤ 1 - x/2` on `[0,1]` (`two_rpow_neg_le`),
the Gauss sum (`sum_range_cast`), and `∑_{j<K} 2^{-j/K} ≤ (3K+1)/4` (`weight_sum`), which gives
the constant `(3K+1)/12` after the factor `1/3`.
-/

namespace CollatzConjecture.TwoLevelWeight

open Finset

theorem two_rpow_neg_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (2 : ℝ) ^ (-x) ≤ 1 - x / 2 := by
  have hc := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-Real.log 2))
    (by linarith : (0 : ℝ) ≤ 1 - x) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  rw [Real.exp_neg, Real.exp_log (by norm_num)] at hc
  rw [Real.rpow_def_of_pos (by norm_num), show Real.log 2 * -x = x * -Real.log 2 by ring]
  linarith

theorem sum_range_cast (n : ℕ) : ∑ j ∈ range n, (j : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem weight_sum {K : ℕ} (hK : 0 < K) :
    ∑ j ∈ range K, (2 : ℝ) ^ (-((j : ℝ) / K)) ≤ (3 * K + 1) / 4 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : ∑ j ∈ range K, (2 : ℝ) ^ (-((j : ℝ) / K)) ≤
      ∑ j ∈ range K, (1 - (j : ℝ) / K / 2) := by
    apply sum_le_sum
    intro j hj
    have hj' : (j : ℝ) < K := by exact_mod_cast mem_range.1 hj
    apply two_rpow_neg_le (div_nonneg (Nat.cast_nonneg j) hKr.le)
    rw [div_le_one hKr]; exact hj'.le
  have h2 : ∑ j ∈ range K, (1 - (j : ℝ) / K / 2) = K - (K * (K - 1) / 2) / K / 2 := by
    rw [sum_sub_distrib, ← sum_div, ← sum_div, sum_range_cast]; simp
  have h3 : (K : ℝ) * (K - 1) / 2 / K / 2 = (K - 1) / 4 := by
    field_simp; ring
  rw [h2, h3] at h1
  linarith

end CollatzConjecture.TwoLevelWeight
