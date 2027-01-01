import Mathlib

/-! [lean-i] DiscountedBoundedBounds: bounded-sequence discounted sums, card and
geometric absolute bounds, two-sided bounds, zero bound.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedBoundedBounds

open Finset

/-- A bounded sequence has discounted sum absolutely at most n*A. -/
theorem discounted_abs_le_card {a : ℕ → ℝ} {A r : ℝ} (hA : 0 ≤ A)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (ha : ∀ k, |a k| ≤ A) (n : ℕ) :
    |∑ k ∈ Finset.range n, a k * r ^ k| ≤ n * A := by
  calc |∑ k ∈ Finset.range n, a k * r ^ k|
      ≤ ∑ k ∈ Finset.range n, |a k * r ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, A := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_of_nonneg (pow_nonneg h0 k)]
        have hw : r ^ k ≤ 1 := pow_le_one₀ h0 h1
        calc |a k| * r ^ k ≤ A * 1 :=
              mul_le_mul (ha k) hw (pow_nonneg h0 k) hA
          _ = A := mul_one A
    _ = n * A := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A bounded sequence has discounted sum at most n*A. -/
theorem discounted_le_card {a : ℕ → ℝ} {A r : ℝ} (hA : 0 ≤ A)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (ha : ∀ k, |a k| ≤ A) (n : ℕ) :
    (∑ k ∈ Finset.range n, a k * r ^ k) ≤ n * A :=
  le_trans (le_abs_self _)
    (discounted_abs_le_card hA h0 h1 ha n)

/-- A bounded sequence has discounted sum at least -(n*A). -/
theorem discounted_ge_neg_card {a : ℕ → ℝ} {A r : ℝ} (hA : 0 ≤ A)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (ha : ∀ k, |a k| ≤ A) (n : ℕ) :
    -(n * A) ≤ ∑ k ∈ Finset.range n, a k * r ^ k :=
  neg_le_of_abs_le (discounted_abs_le_card hA h0 h1 ha n)

/-- A bounded sequence is absolutely at most A times geometric sum. -/
theorem discounted_abs_le_geom {a : ℕ → ℝ} {A r : ℝ} (hA : 0 ≤ A)
    (h0 : 0 ≤ r) (ha : ∀ k, |a k| ≤ A) (n : ℕ) :
    |∑ k ∈ Finset.range n, a k * r ^ k|
      ≤ A * ∑ k ∈ Finset.range n, r ^ k := by
  calc |∑ k ∈ Finset.range n, a k * r ^ k|
      ≤ ∑ k ∈ Finset.range n, |a k * r ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, A * r ^ k := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_of_nonneg (pow_nonneg h0 k)]
        exact mul_le_mul_of_nonneg_right (ha k) (pow_nonneg h0 k)
    _ = A * ∑ k ∈ Finset.range n, r ^ k := by
        rw [Finset.mul_sum]

/-- A nonnegative bounded sequence lies between 0 and n*A. -/
theorem discounted_nonneg_bounded {a : ℕ → ℝ} {A r : ℝ} (hA : 0 ≤ A)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (ha0 : ∀ k, 0 ≤ a k)
    (ha : ∀ k, |a k| ≤ A) (n : ℕ) :
    0 ≤ (∑ k ∈ Finset.range n, a k * r ^ k)
      ∧ (∑ k ∈ Finset.range n, a k * r ^ k) ≤ n * A :=
  ⟨Finset.sum_nonneg fun k _ => mul_nonneg (ha0 k) (pow_nonneg h0 k),
   discounted_le_card hA h0 h1 ha n⟩

/-- With zero bound the discounted sum is zero. -/
theorem discounted_zero_bound {a : ℕ → ℝ} {r : ℝ} (h0 : 0 ≤ r)
    (ha : ∀ k, |a k| ≤ 0) (n : ℕ) :
    (∑ k ∈ Finset.range n, a k * r ^ k) = 0 := by
  have h := discounted_abs_le_geom (le_refl 0) h0 ha n
  simp at h
  exact h

end DiscountedBoundedBounds
