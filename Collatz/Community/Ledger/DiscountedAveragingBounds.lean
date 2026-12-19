import Mathlib

/-! [lean-i] Discounted averaging bounds: normalized geometric weights
sum to 1 - r^n, normalized constant sums, normalized upper/lower bounds,
nonnegativity, additivity, and scaling.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedAveragingBounds

open Finset

/-- Normalized geometric weights sum to 1 - r^n. -/
theorem normalized_weights_sum {r : ℝ} (n : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
  linear_combination -geom_sum_mul r n

/-- Normalized weights have total mass at most one for r in [0,1]. -/
theorem normalized_weights_sum_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (n : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range n, r ^ k ≤ 1 := by
  rw [normalized_weights_sum]
  have h : 0 ≤ r ^ n := pow_nonneg hr0 n
  linarith

/-- A normalized constant discounted sum is A * (1 - r^n). -/
theorem normalized_const {A r : ℝ} (n : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range n, A * r ^ k = A * (1 - r ^ n) := by
  rw [← Finset.mul_sum]
  have h := normalized_weights_sum (r := r) n
  calc (1 - r) * (A * ∑ k ∈ Finset.range n, r ^ k)
      = A * ((1 - r) * ∑ k ∈ Finset.range n, r ^ k) := by ring
    _ = A * (1 - r ^ n) := by rw [h]

/-- Termwise upper bound gives a normalized upper bound. -/
theorem normalized_le {a : ℕ → ℝ} {A r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hA : ∀ k, a k ≤ A) (n : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range n, a k * r ^ k ≤ A * (1 - r ^ n) := by
  have hsum : (∑ k ∈ Finset.range n, a k * r ^ k)
      ≤ ∑ k ∈ Finset.range n, A * r ^ k := by
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (hA k) (pow_nonneg hr0 k)
  calc (1 - r) * ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ (1 - r) * ∑ k ∈ Finset.range n, A * r ^ k :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
    _ = A * (1 - r ^ n) := normalized_const n

/-- Termwise lower bound gives a normalized lower bound. -/
theorem normalized_ge {a : ℕ → ℝ} {A r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hA : ∀ k, A ≤ a k) (n : ℕ) :
    A * (1 - r ^ n) ≤ (1 - r) * ∑ k ∈ Finset.range n, a k * r ^ k := by
  have hsum : (∑ k ∈ Finset.range n, A * r ^ k)
      ≤ ∑ k ∈ Finset.range n, a k * r ^ k := by
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (hA k) (pow_nonneg hr0 k)
  calc A * (1 - r ^ n)
      = (1 - r) * ∑ k ∈ Finset.range n, A * r ^ k := (normalized_const n).symm
    _ ≤ (1 - r) * ∑ k ∈ Finset.range n, a k * r ^ k :=
        mul_le_mul_of_nonneg_left hsum (by linarith)

/-- Normalized sums of nonnegative terms are nonnegative. -/
theorem normalized_nonneg {a : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    0 ≤ (1 - r) * ∑ k ∈ Finset.range n, a k * r ^ k := by
  apply mul_nonneg (by linarith)
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (ha k) (pow_nonneg hr0 k)

/-- Normalization is additive in the summand sequence. -/
theorem normalized_add {a b : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range n, (a k + b k) * r ^ k
      = (1 - r) * (∑ k ∈ Finset.range n, a k * r ^ k)
        + (1 - r) * ∑ k ∈ Finset.range n, b k * r ^ k := by
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

end DiscountedAveragingBounds
