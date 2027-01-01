import Mathlib

/-! [lean-i] DiscountedRecurrenceBounds: discounted-sum recurrences: successor step, head-plus-shifted-tail, two-step, empty, one-term, and successor nonnegativity.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedRecurrenceBounds

open Finset

/-- Successor horizon adds the next discounted term. -/
theorem discounted_succ_step {a : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), a k * r ^ k)
      = (∑ k ∈ Finset.range n, a k * r ^ k) + a n * r ^ n :=
  Finset.sum_range_succ _ _

/-- A discounted sum is its head plus rate times the shifted sum. -/
theorem discounted_head_shift {a : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), a k * r ^ k)
      = a 0 + r * ∑ k ∈ Finset.range n, a (k + 1) * r ^ k := by
  have htail : (∑ k ∈ Finset.range n, a (k + 1) * r ^ (k + 1))
      = r * ∑ k ∈ Finset.range n, a (k + 1) * r ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ]
    ring
  rw [Finset.sum_range_succ', htail]
  simp [add_comm]

/-- Two successor steps add the next two discounted terms. -/
theorem discounted_two_step {a : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), a k * r ^ k)
      = (∑ k ∈ Finset.range n, a k * r ^ k)
        + a n * r ^ n + a (n + 1) * r ^ (n + 1) := by
  rw [show n + 2 = (n + 1) + 1 from rfl, Finset.sum_range_succ,
    Finset.sum_range_succ]

/-- The empty discounted sum is zero. -/
theorem discounted_recurrence_empty {a : ℕ → ℝ} {r : ℝ} :
    (∑ k ∈ Finset.range 0, a k * r ^ k) = 0 := by
  simp

/-- The one-term discounted sum is the initial term. -/
theorem discounted_recurrence_one {a : ℕ → ℝ} {r : ℝ} :
    (∑ k ∈ Finset.range 1, a k * r ^ k) = a 0 := by
  simp

/-- Successor sums of nonnegative terms are nonnegative. -/
theorem discounted_succ_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (n + 1), a k * r ^ k :=
  Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (pow_nonneg hr k)

end DiscountedRecurrenceBounds
