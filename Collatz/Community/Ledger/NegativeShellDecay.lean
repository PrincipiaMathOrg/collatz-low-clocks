import Mathlib

/-!
# Geometric decay of the two shell-series terms (n-44e78e9066)

With `5j ≤ 3t` the small-image term satisfies `(3^j/2^t)^5 ≤ (27/32)^t`; with `3t ≤ 5j + 4`
the binomial-tail bound satisfies `((5/4)^t/(3/2)^j)^5 ≤ (81/16)(3125/3456)^t`.
Both hold for `j = ⌊3t/5⌋`.
-/

namespace CollatzConjecture.NegativeShellTailWeight


theorem small_image_pow5 {t j : ℕ} (h : 5 * j ≤ 3 * t) :
    ((3 : ℝ) ^ j / 2 ^ t) ^ 5 ≤ (27 / 32) ^ t := by
  rw [div_pow, ← pow_mul, ← pow_mul]
  have h1 : (3 : ℝ) ^ (j * 5) ≤ 3 ^ (3 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e1 : (3 : ℝ) ^ (3 * t) = 27 ^ t := by rw [pow_mul]; norm_num
  have e2 : (2 : ℝ) ^ (t * 5) = 32 ^ t := by rw [mul_comm, pow_mul]; norm_num
  rw [e2, div_pow, div_le_div_iff_of_pos_right (by positivity)]
  linarith

theorem tail_pow5 {t j : ℕ} (h : 3 * t ≤ 5 * j + 4) :
    ((5 / 4 : ℝ) ^ t / (3 / 2) ^ j) ^ 5 ≤ 81 / 16 * (3125 / 3456) ^ t := by
  have h1 : (3 / 2 : ℝ) ^ (3 * t) ≤ (3 / 2) ^ (5 * j + 4) :=
    pow_le_pow_right₀ (by norm_num) h
  have hj : (0 : ℝ) < ((3 / 2) ^ j) ^ 5 := by positivity
  rw [div_pow, div_le_iff₀ hj]
  have e1 : ((5 / 4 : ℝ) ^ t) ^ 5 = (3125 / 3456) ^ t * (3 / 2) ^ (3 * t) := by
    rw [← pow_mul, mul_comm t 5, pow_mul, pow_mul, ← mul_pow]; norm_num
  have e2 : (3 / 2 : ℝ) ^ (5 * j + 4) = 81 / 16 * ((3 / 2) ^ j) ^ 5 := by
    rw [pow_add, ← pow_mul, mul_comm 5 j]; norm_num; ring
  have hc : (0 : ℝ) ≤ (3125 / 3456) ^ t := by positivity
  rw [e1]
  calc (3125 / 3456 : ℝ) ^ t * (3 / 2) ^ (3 * t) ≤ (3125 / 3456) ^ t * (3 / 2) ^ (5 * j + 4) :=
        mul_le_mul_of_nonneg_left h1 hc
    _ = 81 / 16 * (3125 / 3456) ^ t * ((3 / 2) ^ j) ^ 5 := by rw [e2]; ring

end CollatzConjecture.NegativeShellTailWeight
