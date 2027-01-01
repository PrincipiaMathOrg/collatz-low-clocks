import Mathlib

/-! [lean-i] Discounted increment bounds: exact successor increment,
increment nonnegativity and domination, block-as-horizon-difference,
increment antitonicity for antitone terms at r <= 1, and the two-step
increment formula.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedIncrementBounds

open Finset

/-- Exact successor increment of a discounted sum. -/
theorem discounted_increment_eq {a : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), a k * r ^ k)
        - ∑ k ∈ Finset.range n, a k * r ^ k
      = a n * r ^ n := by
  rw [Finset.sum_range_succ]
  ring

/-- The successor increment is nonnegative for nonnegative terms, r >= 0. -/
theorem discounted_increment_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    0 ≤ (∑ k ∈ Finset.range (n + 1), a k * r ^ k)
        - ∑ k ∈ Finset.range n, a k * r ^ k := by
  rw [discounted_increment_eq]
  exact mul_nonneg (ha n) (pow_nonneg hr n)

/-- Increment domination by A * r ^ n when a n <= A. -/
theorem discounted_increment_le_of_le {a : ℕ → ℝ} {A r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) (h : a n ≤ A) :
    (∑ k ∈ Finset.range (n + 1), a k * r ^ k)
        - ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ A * r ^ n := by
  rw [discounted_increment_eq]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hr n)

/-- A block sum is the difference of two horizon sums. -/
theorem block_eq_horizon_sub {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k)
      = (∑ k ∈ Finset.range (m + n), a k * r ^ k)
        - ∑ k ∈ Finset.range m, a k * r ^ k := by
  rw [Finset.sum_range_add]
  ring

/-- Increments are antitone when terms are antitone and r in [0,1]. -/
theorem discounted_increment_antitone {a : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (ha : ∀ k, 0 ≤ a k) (hanti : ∀ k, a (k + 1) ≤ a k)
    (n : ℕ) :
    a (n + 1) * r ^ (n + 1) ≤ a n * r ^ n := by
  have h1 : a (n + 1) * r ^ (n + 1) ≤ a n * r ^ (n + 1) :=
    mul_le_mul_of_nonneg_right (hanti n) (pow_nonneg hr0 _)
  have h2 : a n * r ^ (n + 1) ≤ a n * r ^ n := by
    rw [pow_succ]
    have h3 : r ^ n * r ≤ r ^ n * 1 :=
      mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr0 n)
    calc a n * (r ^ n * r) ≤ a n * (r ^ n * 1) :=
          mul_le_mul_of_nonneg_left h3 (ha n)
    _ = a n * r ^ n := by ring
  exact le_trans h1 h2

/-- Two-step increment formula. -/
theorem discounted_increment_two {a : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), a k * r ^ k)
        - ∑ k ∈ Finset.range n, a k * r ^ k
      = a n * r ^ n + a (n + 1) * r ^ (n + 1) := by
  have h1 : n + 2 = (n + 1) + 1 := by omega
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
  ring

end DiscountedIncrementBounds
