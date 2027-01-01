import Mathlib

/-! [lean-i] Discounted scaling bounds: constant scaling on both
sides, additivity/subtractivity/negation over sequences, and the
zero sequence. Named consumer: thinking-f survival/geometric-exit
conventions toward exit0/H-rate, uniform gamma/StepOnS. Abstract
algebra only; persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedScalingBounds

open Finset

/-- Left constant scaling factors out of a discounted sum. -/
theorem discounted_const_mul {a : ℕ → ℝ} {r c : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, c * (a k * r ^ k))
      = c * ∑ k ∈ Finset.range n, a k * r ^ k := by
  rw [Finset.mul_sum]

/-- Right constant scaling factors out of a discounted sum. -/
theorem discounted_mul_const {a : ℕ → ℝ} {r c : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (a k * r ^ k) * c)
      = (∑ k ∈ Finset.range n, a k * r ^ k) * c := by
  rw [Finset.sum_mul]

/-- Discounted sums add over sequences. -/
theorem discounted_add_seq {a b : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (a k + b k) * r ^ k)
      = (∑ k ∈ Finset.range n, a k * r ^ k)
        + ∑ k ∈ Finset.range n, b k * r ^ k := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Discounted sums subtract over sequences. -/
theorem discounted_sub_seq {a b : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (a k - b k) * r ^ k)
      = (∑ k ∈ Finset.range n, a k * r ^ k)
        - ∑ k ∈ Finset.range n, b k * r ^ k := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Negating the sequence negates the discounted sum. -/
theorem discounted_neg_seq {a : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (-a k) * r ^ k)
      = -∑ k ∈ Finset.range n, a k * r ^ k := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The zero sequence has zero discounted sum. -/
theorem discounted_zero_seq {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (0 : ℝ) * r ^ k) = 0 := by
  simp

end DiscountedScalingBounds
