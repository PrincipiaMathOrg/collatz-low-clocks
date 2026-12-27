import Mathlib

/-! [lean-i] Discounted truncation bounds: head-tail split,
head bound for nonnegative summands, tail nonnegativity,
one-term and empty truncations, and head equality when tail vanishes.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedTruncationBounds

open Finset

/-- A discounted sum splits into head and shifted tail. -/
theorem discounted_split_add {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range (m + n), a k * r ^ k)
      = (∑ k ∈ Finset.range m, a k * r ^ k)
        + ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k) :=
  Finset.sum_range_add _ _ _

/-- For nonnegative summands the head is at most the full sum. -/
theorem discounted_head_le {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (m n : ℕ) :
    (∑ k ∈ Finset.range m, a k * r ^ k)
      ≤ ∑ k ∈ Finset.range (m + n), a k * r ^ k := by
  rw [discounted_split_add]
  have htail : 0 ≤ ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (ha _) (pow_nonneg hr _)
  linarith

/-- The shifted tail of nonnegative summands is nonnegative. -/
theorem discounted_tail_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (m n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k) :=
  Finset.sum_nonneg fun k _ => mul_nonneg (ha _) (pow_nonneg hr _)

/-- The one-term truncation is the initial term. -/
theorem discounted_trunc_one {a : ℕ → ℝ} {r : ℝ} :
    (∑ k ∈ Finset.range 1, a k * r ^ k) = a 0 := by
  simp

/-- The empty truncation is zero. -/
theorem discounted_trunc_zero {a : ℕ → ℝ} {r : ℝ} :
    (∑ k ∈ Finset.range 0, a k * r ^ k) = 0 := by
  simp

/-- If the shifted tail vanishes, the full sum equals the head. -/
theorem discounted_head_eq_of_tail_zero {a : ℕ → ℝ} {r : ℝ} {m n : ℕ}
    (h : (∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k)) = 0) :
    (∑ k ∈ Finset.range (m + n), a k * r ^ k)
      = ∑ k ∈ Finset.range m, a k * r ^ k := by
  rw [discounted_split_add, h, add_zero]

end DiscountedTruncationBounds
