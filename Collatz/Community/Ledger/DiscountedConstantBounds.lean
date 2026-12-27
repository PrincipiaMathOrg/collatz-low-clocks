import Mathlib

/-! [lean-i] DiscountedConstantBounds: constant-sequence discounted sums: factorisation, nonnegativity, monotonicity in the constant, additivity, zero and unit constants.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedConstantBounds

open Finset

/-- A constant discounted sum factors as constant times geometric sum. -/
theorem discounted_const_factor {c r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, c * r ^ k)
      = c * ∑ k ∈ Finset.range n, r ^ k := by
  rw [Finset.mul_sum]

/-- A nonnegative constant has nonnegative discounted sum. -/
theorem discounted_const_nonneg {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (n : ℕ) : 0 ≤ ∑ k ∈ Finset.range n, c * r ^ k :=
  Finset.sum_nonneg fun k _ => mul_nonneg hc (pow_nonneg hr k)

/-- Constant discounted sums are monotone in the constant. -/
theorem discounted_const_mono {c d r : ℝ} (h : c ≤ d) (hr : 0 ≤ r)
    (n : ℕ) :
    (∑ k ∈ Finset.range n, c * r ^ k)
      ≤ ∑ k ∈ Finset.range n, d * r ^ k :=
  Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right h (pow_nonneg hr k)

/-- Constant discounted sums add in the constant. -/
theorem discounted_const_add {c d r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (c + d) * r ^ k)
      = (∑ k ∈ Finset.range n, c * r ^ k)
        + ∑ k ∈ Finset.range n, d * r ^ k := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The zero constant has zero discounted sum. -/
theorem discounted_const_zero {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (0 : ℝ) * r ^ k) = 0 := by
  simp

/-- The unit constant gives the geometric sum. -/
theorem discounted_const_one {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 : ℝ) * r ^ k)
      = ∑ k ∈ Finset.range n, r ^ k := by
  simp

end DiscountedConstantBounds
