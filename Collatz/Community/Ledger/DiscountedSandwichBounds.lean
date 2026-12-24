import Mathlib

/-! [lean-i] Discounted sandwich bounds: termwise sandwich, constant
sandwich, squeeze at equal constants, scaling a sandwich, adding
sandwiches, and sandwich width.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedSandwichBounds

open Finset

/-- Termwise bounds sandwich the discounted sums. -/
theorem discounted_sum_sandwich {a b c : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ k, a k ≤ b k) (hbc : ∀ k, b k ≤ c k) (n : ℕ) :
    (∑ k ∈ Finset.range n, a k * r ^ k)
        ≤ ∑ k ∈ Finset.range n, b k * r ^ k
      ∧ (∑ k ∈ Finset.range n, b k * r ^ k)
        ≤ ∑ k ∈ Finset.range n, c k * r ^ k := by
  constructor
  · apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (hab k) (pow_nonneg hr k)
  · apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (hbc k) (pow_nonneg hr k)

/-- Constant term bounds sandwich by constant multiples of the geom sum. -/
theorem discounted_sum_const_sandwich {a : ℕ → ℝ} {A B r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ k, A ≤ a k) (hB : ∀ k, a k ≤ B) (n : ℕ) :
    A * (∑ k ∈ Finset.range n, r ^ k)
        ≤ ∑ k ∈ Finset.range n, a k * r ^ k
      ∧ (∑ k ∈ Finset.range n, a k * r ^ k)
        ≤ B * ∑ k ∈ Finset.range n, r ^ k := by
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (hA k) (pow_nonneg hr k)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (hB k) (pow_nonneg hr k)

/-- Equal constant bounds squeeze the discounted sum exactly. -/
theorem discounted_sum_squeeze_const {a : ℕ → ℝ} {A r : ℝ}
    (h : ∀ k, a k = A) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k * r ^ k
      = A * ∑ k ∈ Finset.range n, r ^ k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h k]

/-- Scaling by a nonnegative constant preserves a sandwich. -/
theorem discounted_sandwich_scale {a b c : ℕ → ℝ} {r t : ℝ} (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hab : ∀ k, a k ≤ b k) (hbc : ∀ k, b k ≤ c k) (n : ℕ) :
    t * (∑ k ∈ Finset.range n, a k * r ^ k)
        ≤ t * ∑ k ∈ Finset.range n, b k * r ^ k
      ∧ t * (∑ k ∈ Finset.range n, b k * r ^ k)
        ≤ t * ∑ k ∈ Finset.range n, c k * r ^ k := by
  obtain ⟨h1, h2⟩ := discounted_sum_sandwich hr hab hbc n
  exact ⟨mul_le_mul_of_nonneg_left h1 ht, mul_le_mul_of_nonneg_left h2 ht⟩

/-- Adding two sandwiches preserves the bounds. -/
theorem discounted_sandwich_add {a b c d e f : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ k, a k ≤ b k) (hbc : ∀ k, b k ≤ c k)
    (hde : ∀ k, d k ≤ e k) (hef : ∀ k, e k ≤ f k) (n : ℕ) :
    (∑ k ∈ Finset.range n, a k * r ^ k)
        + (∑ k ∈ Finset.range n, d k * r ^ k)
      ≤ (∑ k ∈ Finset.range n, b k * r ^ k)
        + ∑ k ∈ Finset.range n, e k * r ^ k
    ∧ (∑ k ∈ Finset.range n, b k * r ^ k)
        + (∑ k ∈ Finset.range n, e k * r ^ k)
      ≤ (∑ k ∈ Finset.range n, c k * r ^ k)
        + ∑ k ∈ Finset.range n, f k * r ^ k := by
  obtain ⟨h1, h2⟩ := discounted_sum_sandwich hr hab hbc n
  obtain ⟨h3, h4⟩ := discounted_sum_sandwich hr hde hef n
  exact ⟨add_le_add h1 h3, add_le_add h2 h4⟩

/-- The sandwich width is the discounted sum of termwise widths. -/
theorem discounted_sandwich_width {a c : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, c k * r ^ k)
        - ∑ k ∈ Finset.range n, a k * r ^ k
      = ∑ k ∈ Finset.range n, (c k - a k) * r ^ k := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

end DiscountedSandwichBounds
