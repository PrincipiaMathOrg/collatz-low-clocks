import Mathlib

/-! [lean-i] DiscountedAverageBounds: horizon-normalised discounted sums,
constant/mono/nonneg/scale/add/zero. Named consumer: thinking-f
survival/geometric-exit conventions toward exit0/H-rate, uniform
gamma/StepOnS. Abstract algebra only; persistence/Gamma/StepOnS
NOT established. -/

namespace DiscountedAverageBounds

open Finset

/-- The average of a constant discounted sum. -/
theorem discounted_avg_const {c r : ℝ} (n : ℕ) :
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, c * r ^ k)
      = c * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, r ^ k) := by
  have h : (∑ k ∈ Finset.range n, c * r ^ k)
      = c * ∑ k ∈ Finset.range n, r ^ k := by
    rw [Finset.mul_sum]
  rw [h]
  ring

/-- Discounted averages are monotone in the sequence. -/
theorem discounted_avg_mono {a b : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k, a k ≤ b k) (n : ℕ) :
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, a k * r ^ k)
      ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, b k * r ^ k := by
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (h k) (pow_nonneg hr k)

/-- Discounted averages of nonnegative terms are nonnegative. -/
theorem discounted_avg_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k * r ^ k :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (pow_nonneg hr k))

/-- Scaling a sequence scales its discounted average. -/
theorem discounted_avg_scale {a : ℕ → ℝ} {r c : ℝ} (n : ℕ) :
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, (c * a k) * r ^ k)
      = c * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k * r ^ k) := by
  have h : (∑ k ∈ Finset.range n, (c * a k) * r ^ k)
      = c * ∑ k ∈ Finset.range n, a k * r ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  ring

/-- Discounted averages add over sequences. -/
theorem discounted_avg_add {a b : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, (a k + b k) * r ^ k)
      = (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, a k * r ^ k)
        + (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, b k * r ^ k := by
  have h : (∑ k ∈ Finset.range n, (a k + b k) * r ^ k)
      = (∑ k ∈ Finset.range n, a k * r ^ k)
        + ∑ k ∈ Finset.range n, b k * r ^ k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  ring

/-- The discounted average of the zero sequence is zero. -/
theorem discounted_avg_zero {r : ℝ} (n : ℕ) :
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, (0 : ℝ) * r ^ k) = 0 := by
  simp

end DiscountedAverageBounds
