import Mathlib

/-! [lean-i] Discounted extension bounds: append-term identity,
horizon monotonicity for nonnegative summands, drop-last form,
two-step extension, zero extension, and empty horizon.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedExtensionBounds

open Finset

/-- Appending one horizon step adds exactly the new term. -/
theorem discounted_extend_succ {a : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), a k * r ^ k)
      = (∑ k ∈ Finset.range n, a k * r ^ k) + a n * r ^ n :=
  Finset.sum_range_succ _ _

/-- Nonnegative summands make the discounted sum horizon-monotone. -/
theorem discounted_horizon_mono {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) {m n : ℕ} (h : m ≤ n) :
    (∑ k ∈ Finset.range m, a k * r ^ k)
      ≤ ∑ k ∈ Finset.range n, a k * r ^ k := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono h
  · intro k _ _
    exact mul_nonneg (ha k) (pow_nonneg hr k)

/-- Dropping the last term subtracts exactly that term. -/
theorem discounted_drop_last {a : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, a k * r ^ k)
      = (∑ k ∈ Finset.range (n + 1), a k * r ^ k) - a n * r ^ n := by
  rw [discounted_extend_succ]
  ring

/-- Two-step extension adds the two new terms. -/
theorem discounted_extend_two {a : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), a k * r ^ k)
      = (∑ k ∈ Finset.range n, a k * r ^ k)
        + a n * r ^ n + a (n + 1) * r ^ (n + 1) := by
  rw [show n + 2 = (n + 1) + 1 from rfl, discounted_extend_succ,
    discounted_extend_succ]

/-- Extending by a zero term changes nothing. -/
theorem discounted_extend_zero_term {a : ℕ → ℝ} {r : ℝ} {n : ℕ}
    (h : a n = 0) :
    (∑ k ∈ Finset.range (n + 1), a k * r ^ k)
      = ∑ k ∈ Finset.range n, a k * r ^ k := by
  rw [discounted_extend_succ, h, zero_mul, add_zero]

/-- The empty horizon sum is zero. -/
theorem discounted_empty {a : ℕ → ℝ} {r : ℝ} :
    (∑ k ∈ Finset.range 0, a k * r ^ k) = 0 := by
  simp

end DiscountedExtensionBounds
