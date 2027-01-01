import Mathlib

/-! [lean-i] DiscountedSquareTailBounds: squared-term tails, nonnegativity, empty/one/zero forms, scaling, extension
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedSquareTailBounds

open Finset


/-- Squared-term tails are nonnegative. -/
theorem discounted_squaretail_nonneg {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, (a (m + k) * r ^ (m + k)) ^ 2 :=
  Finset.sum_nonneg fun k _ => sq_nonneg _

/-- The empty squared-term tail is zero. -/
theorem discounted_squaretail_empty {a : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 0, (a (m + k) * r ^ (m + k)) ^ 2) = 0 := by
  simp

/-- A one-term squared-term tail. -/
theorem discounted_squaretail_one {a : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 1, (a (m + k) * r ^ (m + k)) ^ 2)
      = (a m * r ^ m) ^ 2 := by
  simp

/-- Zero-coefficient squared-term tails sum to zero. -/
theorem discounted_squaretail_zero {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, ((0 : ℝ) * r ^ (m + k)) ^ 2) = 0 := by
  simp

/-- Scaling coefficients scales squared-term tails by the square. -/
theorem discounted_squaretail_scale {a : ℕ → ℝ} {c r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, ((c * a (m + k)) * r ^ (m + k)) ^ 2)
      = c ^ 2 * ∑ k ∈ Finset.range n, (a (m + k) * r ^ (m + k)) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Extending a squared-term tail adds the next squared term. -/
theorem discounted_squaretail_succ {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (a (m + k) * r ^ (m + k)) ^ 2)
      = (∑ k ∈ Finset.range n, (a (m + k) * r ^ (m + k)) ^ 2)
        + (a (m + n) * r ^ (m + n)) ^ 2 :=
  Finset.sum_range_succ _ _

end DiscountedSquareTailBounds
