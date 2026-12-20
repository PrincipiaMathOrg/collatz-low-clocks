import Mathlib

/-! [lean-i] Discounted convex-combination bounds: convex combination
identity, betweenness, constant case, nonnegativity, monotonicity in
the mixing weight, and endpoint cases.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedConvexBounds

open Finset

/-- A convex combination of summands gives the convex combination of
discounted sums. -/
theorem discounted_convex_eq {a b : ℕ → ℝ} {r t : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (t * a k + (1 - t) * b k) * r ^ k)
      = t * (∑ k ∈ Finset.range n, a k * r ^ k)
        + (1 - t) * ∑ k ∈ Finset.range n, b k * r ^ k := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The convex combination lies between the two discounted sums when
the first summand sequence dominates the second. -/
theorem discounted_convex_between {a b : ℕ → ℝ} {r t : ℝ} (hr : 0 ≤ r)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : ∀ k, b k ≤ a k) (n : ℕ) :
    (∑ k ∈ Finset.range n, b k * r ^ k)
        ≤ ∑ k ∈ Finset.range n, (t * a k + (1 - t) * b k) * r ^ k
      ∧ (∑ k ∈ Finset.range n, (t * a k + (1 - t) * b k) * r ^ k)
        ≤ ∑ k ∈ Finset.range n, a k * r ^ k := by
  constructor
  · apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr k)
    have h1 : t * b k ≤ t * a k := mul_le_mul_of_nonneg_left (h k) ht0
    linarith
  · apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr k)
    have h1 : (1 - t) * b k ≤ (1 - t) * a k :=
      mul_le_mul_of_nonneg_left (h k) (by linarith)
    linarith

/-- Convex combination of two constants is the constant mixture. -/
theorem discounted_convex_const {A B r t : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (t * A + (1 - t) * B) * r ^ k)
      = (t * A + (1 - t) * B) * ∑ k ∈ Finset.range n, r ^ k := by
  rw [Finset.mul_sum]

/-- Convex combinations of nonnegative summands stay nonnegative. -/
theorem discounted_convex_nonneg {a b : ℕ → ℝ} {r t : ℝ} (hr : 0 ≤ r)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, (t * a k + (1 - t) * b k) * r ^ k := by
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg _ (pow_nonneg hr k)
  exact add_nonneg (mul_nonneg ht0 (ha k))
    (mul_nonneg (by linarith) (hb k))

/-- Increasing the mixing weight increases the sum when a dominates b. -/
theorem discounted_convex_mono_weight {a b : ℕ → ℝ} {r s t : ℝ}
    (hr : 0 ≤ r) (hst : s ≤ t) (h : ∀ k, b k ≤ a k) (n : ℕ) :
    (∑ k ∈ Finset.range n, (s * a k + (1 - s) * b k) * r ^ k)
      ≤ ∑ k ∈ Finset.range n, (t * a k + (1 - t) * b k) * r ^ k := by
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr k)
  have h1 : (t - s) * b k ≤ (t - s) * a k :=
    mul_le_mul_of_nonneg_left (h k) (by linarith)
  linarith

/-- Endpoint weights recover the two discounted sums. -/
theorem discounted_convex_endpoints {a b : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, ((1 : ℝ) * a k + (1 - 1) * b k) * r ^ k)
        = ∑ k ∈ Finset.range n, a k * r ^ k
      ∧ (∑ k ∈ Finset.range n, ((0 : ℝ) * a k + (1 - 0) * b k) * r ^ k)
        = ∑ k ∈ Finset.range n, b k * r ^ k := by
  constructor
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

end DiscountedConvexBounds
