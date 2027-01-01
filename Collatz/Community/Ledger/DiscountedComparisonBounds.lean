import Mathlib

/-! [lean-i] Discounted comparison bounds: termwise comparison, scaling,
additivity, shift factorisation, head/tail splitting at a horizon, and
the triangle bound for discounted sums.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedComparisonBounds

open Finset

/-- Termwise comparison of discounted sums at r >= 0. -/
theorem discounted_sum_le_of_termwise {a b : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) (h : ∀ k ∈ Finset.range n, a k ≤ b k) :
    ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ ∑ k ∈ Finset.range n, b k * r ^ k := by
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_right (h k hk) (pow_nonneg hr k)

/-- Scaling a discounted sum. -/
theorem discounted_sum_scaling {a : ℕ → ℝ} {c r : ℝ} (n : ℕ) :
    ∑ k ∈ Finset.range n, (c * a k) * r ^ k
      = c * ∑ k ∈ Finset.range n, a k * r ^ k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Additivity of discounted sums. -/
theorem discounted_sum_add {a b : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    ∑ k ∈ Finset.range n, (a k + b k) * r ^ k
      = (∑ k ∈ Finset.range n, a k * r ^ k)
        + ∑ k ∈ Finset.range n, b k * r ^ k := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Shift factorisation: shifting the index by m pulls out r ^ m. -/
theorem discounted_sum_shift {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    ∑ k ∈ Finset.range n, a (k + m) * r ^ (k + m)
      = r ^ m * ∑ k ∈ Finset.range n, a (k + m) * r ^ k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add]
  ring

/-- Head/tail splitting of a discounted sum at horizon m. -/
theorem discounted_sum_split {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    ∑ k ∈ Finset.range (m + n), a k * r ^ k
      = (∑ k ∈ Finset.range m, a k * r ^ k)
        + r ^ m * ∑ k ∈ Finset.range n, a (m + k) * r ^ k := by
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add]
  ring

/-- Triangle bound for a discounted sum at r >= 0. -/
theorem discounted_sum_abs_le {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    |∑ k ∈ Finset.range n, a k * r ^ k|
      ≤ ∑ k ∈ Finset.range n, |a k| * r ^ k := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul, abs_pow, abs_of_nonneg hr]

end DiscountedComparisonBounds
