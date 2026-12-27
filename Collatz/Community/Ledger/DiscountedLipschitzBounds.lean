import Mathlib

/-! [lean-i] Discounted Lipschitz bounds: absolute difference bound,
uniform-error bound, constant-shift exactness, scaling, and triangle
form for discounted sums.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedLipschitzBounds

open Finset

/-- The discounted-sum difference is bounded by the discounted sum of
absolute termwise differences. -/
theorem discounted_abs_sub_le {a b : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    |(∑ k ∈ Finset.range n, a k * r ^ k)
        - ∑ k ∈ Finset.range n, b k * r ^ k|
      ≤ ∑ k ∈ Finset.range n, |a k - b k| * r ^ k := by
  have h : (∑ k ∈ Finset.range n, a k * r ^ k)
        - ∑ k ∈ Finset.range n, b k * r ^ k
      = ∑ k ∈ Finset.range n, (a k - b k) * r ^ k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [h]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hr k)]

/-- A uniform termwise error eps bounds the discounted-sum error by
eps times the geometric sum. -/
theorem discounted_abs_sub_le_eps {a b : ℕ → ℝ} {r eps : ℝ} (hr : 0 ≤ r)
    (h : ∀ k, |a k - b k| ≤ eps) (n : ℕ) :
    |(∑ k ∈ Finset.range n, a k * r ^ k)
        - ∑ k ∈ Finset.range n, b k * r ^ k|
      ≤ eps * ∑ k ∈ Finset.range n, r ^ k := by
  refine le_trans (discounted_abs_sub_le hr n) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (h k) (pow_nonneg hr k)

/-- Adding a constant to every summand shifts the discounted sum by
the constant times the geometric sum. -/
theorem discounted_const_shift {a : ℕ → ℝ} {c r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (a k + c) * r ^ k)
      = (∑ k ∈ Finset.range n, a k * r ^ k)
        + c * ∑ k ∈ Finset.range n, r ^ k := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Scaling both sequences scales the absolute difference bound. -/
theorem discounted_abs_sub_scale {a b : ℕ → ℝ} {r t : ℝ} (hr : 0 ≤ r)
    (n : ℕ) :
    |(∑ k ∈ Finset.range n, (t * a k) * r ^ k)
        - ∑ k ∈ Finset.range n, (t * b k) * r ^ k|
      ≤ |t| * ∑ k ∈ Finset.range n, |a k - b k| * r ^ k := by
  have h1 : (∑ k ∈ Finset.range n, (t * a k) * r ^ k)
      = t * ∑ k ∈ Finset.range n, a k * r ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have h2 : (∑ k ∈ Finset.range n, (t * b k) * r ^ k)
      = t * ∑ k ∈ Finset.range n, b k * r ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [h1, h2, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (discounted_abs_sub_le hr n)
    (abs_nonneg t)

/-- Triangle form through a third sequence. -/
theorem discounted_abs_sub_triangle {a b c : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) :
    |(∑ k ∈ Finset.range n, a k * r ^ k)
        - ∑ k ∈ Finset.range n, c k * r ^ k|
      ≤ (∑ k ∈ Finset.range n, |a k - b k| * r ^ k)
        + ∑ k ∈ Finset.range n, |b k - c k| * r ^ k := by
  refine le_trans (discounted_abs_sub_le hr n) ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have h : |a k - c k| ≤ |a k - b k| + |b k - c k| := by
    have := abs_add_le (a k - b k) (b k - c k)
    have he : a k - b k + (b k - c k) = a k - c k := by ring
    rwa [he] at this
  calc |a k - c k| * r ^ k
      ≤ (|a k - b k| + |b k - c k|) * r ^ k :=
        mul_le_mul_of_nonneg_right h (pow_nonneg hr k)
    _ = |a k - b k| * r ^ k + |b k - c k| * r ^ k := by ring

/-- Equal sequences have zero discounted-sum difference. -/
theorem discounted_abs_sub_self {a : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    |(∑ k ∈ Finset.range n, a k * r ^ k)
        - ∑ k ∈ Finset.range n, a k * r ^ k| = 0 := by
  rw [sub_self, abs_zero]

end DiscountedLipschitzBounds
