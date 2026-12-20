import Mathlib

/-! [lean-i] Discounted shift bounds: shift factorisation, shifted
termwise comparison, shifted constant domination, shifted
nonnegativity, shift additivity, and two-step shift.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedShiftBounds

open Finset

/-- Shifting the horizon factors out r^m. -/
theorem discounted_shift_factor {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, a (k + m) * r ^ (k + m))
      = r ^ m * ∑ k ∈ Finset.range n, a (k + m) * r ^ k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add]
  ring

/-- Termwise comparison is preserved after shifting. -/
theorem discounted_shift_mono {a b : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k, a k ≤ b k) (m n : ℕ) :
    (∑ k ∈ Finset.range n, a (k + m) * r ^ (k + m))
      ≤ ∑ k ∈ Finset.range n, b (k + m) * r ^ (k + m) := by
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (h (k + m)) (pow_nonneg hr (k + m))

/-- A constant bound dominates a shifted discounted sum. -/
theorem discounted_shift_const_le {a : ℕ → ℝ} {A r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ k, a k ≤ A) (m n : ℕ) :
    (∑ k ∈ Finset.range n, a (k + m) * r ^ (k + m))
      ≤ A * ∑ k ∈ Finset.range n, r ^ (k + m) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (hA (k + m)) (pow_nonneg hr (k + m))

/-- Shifted discounted sums of nonnegative terms are nonnegative. -/
theorem discounted_shift_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (m n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, a (k + m) * r ^ (k + m) := by
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (ha (k + m)) (pow_nonneg hr (k + m))

/-- Shifting is additive in the summand sequence. -/
theorem discounted_shift_add {a b : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, (a (k + m) + b (k + m)) * r ^ (k + m))
      = (∑ k ∈ Finset.range n, a (k + m) * r ^ (k + m))
        + ∑ k ∈ Finset.range n, b (k + m) * r ^ (k + m) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Shifting by m then by p is shifting by m + p, with factor r^(m+p). -/
theorem discounted_shift_shift {a : ℕ → ℝ} {r : ℝ} (m p n : ℕ) :
    (∑ k ∈ Finset.range n, a (k + (m + p)) * r ^ (k + (m + p)))
      = r ^ (m + p) * ∑ k ∈ Finset.range n, a (k + (m + p)) * r ^ k :=
  discounted_shift_factor (m + p) n

end DiscountedShiftBounds
