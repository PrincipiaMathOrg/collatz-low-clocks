import Mathlib

/-! [lean-i] Discounted weight bounds: nonnegativity and unit bound
for discount weights, exponent addition/successor, term absolute
bound, and positivity. Named consumer: thinking-f survival/
geometric-exit conventions toward exit0/H-rate, uniform gamma/StepOnS.
Abstract algebra only; persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedWeightBounds

open Finset

/-- Discount weights are nonnegative for nonnegative rate. -/
theorem discounted_weight_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ r ^ k :=
  pow_nonneg hr k

/-- Discount weights are at most one for rate in [0,1]. -/
theorem discounted_weight_le_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (k : ℕ) : r ^ k ≤ 1 :=
  pow_le_one₀ h0 h1

/-- Weights multiply over exponent addition. -/
theorem discounted_weight_mul_add {r : ℝ} (m n : ℕ) :
    r ^ (m + n) = r ^ m * r ^ n :=
  pow_add r m n

/-- Successor weight is rate times current weight. -/
theorem discounted_weight_succ {r : ℝ} (k : ℕ) :
    r ^ (k + 1) = r ^ k * r :=
  pow_succ r k

/-- A discounted term is absolutely bounded by its coefficient. -/
theorem discounted_term_abs_le {a : ℕ → ℝ} {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) (k : ℕ) : |a k * r ^ k| ≤ |a k| := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 k)]
  have hw : r ^ k ≤ 1 := pow_le_one₀ h0 h1
  have ha : 0 ≤ |a k| := abs_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hw ha]

/-- Discount weights are positive for positive rate. -/
theorem discounted_weight_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < r ^ k :=
  pow_pos hr k

end DiscountedWeightBounds
