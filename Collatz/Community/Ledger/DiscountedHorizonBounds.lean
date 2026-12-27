import Mathlib

/-! [lean-i] Discounted horizon bounds: successor increment, horizon
monotonicity, nonnegativity, const-geometric domination, increment
domination, and positivity from a single positive term.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedHorizonBounds

open Finset

/-- Successor increment of a discounted sum. -/
theorem discounted_sum_succ {a : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a k * r ^ k
      = (∑ k ∈ Finset.range n, a k * r ^ k) + a n * r ^ n := by
  rw [Finset.sum_range_succ]

/-- A discounted sum of nonnegative terms at r >= 0 is nonnegative. -/
theorem discounted_sum_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, a k * r ^ k := by
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (ha k) (pow_nonneg hr k)

/-- Horizon monotonicity for nonnegative terms at r >= 0. -/
theorem discounted_sum_mono_horizon {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) {n m : ℕ} (h : n ≤ m) :
    ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ ∑ k ∈ Finset.range m, a k * r ^ k := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  · intro k _ _
    exact mul_nonneg (ha k) (pow_nonneg hr k)

/-- Const-geometric domination: a k <= A throughout. -/
theorem discounted_sum_le_const_geom {a : ℕ → ℝ} {A r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) (h : ∀ k ∈ Finset.range n, a k ≤ A) :
    ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ A * ∑ k ∈ Finset.range n, r ^ k := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_right (h k hk) (pow_nonneg hr k)

/-- The successor increment is dominated by A * r ^ n when a n <= A. -/
theorem discounted_increment_le {a : ℕ → ℝ} {A r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) (h : a n ≤ A) :
    (∑ k ∈ Finset.range (n + 1), a k * r ^ k)
        - ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ A * r ^ n := by
  rw [discounted_sum_succ]
  have h1 : a n * r ^ n ≤ A * r ^ n :=
    mul_le_mul_of_nonneg_right h (pow_nonneg hr n)
  linarith

/-- Positivity from one positive term inside the horizon (r > 0). -/
theorem discounted_sum_pos_of_pos {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ k, 0 ≤ a k) {k n : ℕ} (hk : k < n) (hak : 0 < a k) :
    0 < ∑ j ∈ Finset.range n, a j * r ^ j := by
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (ha j) (pow_nonneg hr.le j)
  · exact ⟨k, Finset.mem_range.mpr hk,
      mul_pos hak (pow_pos hr k)⟩

end DiscountedHorizonBounds
