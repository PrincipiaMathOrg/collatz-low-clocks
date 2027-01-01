import Mathlib

/-! [lean-i] DiscountedEnergyTailBounds: coefficient-energy tails, nonnegativity, empty/one/zero forms, extension, horizon monotonicity
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedEnergyTailBounds

open Finset


/-- Coefficient-energy tails at a nonnegative rate are nonnegative. -/
theorem discounted_energytail_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (m n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, (a (m + k)) ^ 2 * r ^ (m + k) :=
  Finset.sum_nonneg fun k _ =>
    mul_nonneg (sq_nonneg _) (pow_nonneg hr _)

/-- The empty energy tail is zero. -/
theorem discounted_energytail_empty {a : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 0, (a (m + k)) ^ 2 * r ^ (m + k)) = 0 := by
  simp

/-- A one-term energy tail. -/
theorem discounted_energytail_one {a : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 1, (a (m + k)) ^ 2 * r ^ (m + k))
      = (a m) ^ 2 * r ^ m := by
  simp

/-- Zero-coefficient energy tails sum to zero. -/
theorem discounted_energytail_zero {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, ((0 : ℝ)) ^ 2 * r ^ (m + k)) = 0 := by
  simp

/-- Extending an energy tail adds the next energy term. -/
theorem discounted_energytail_succ {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (a (m + k)) ^ 2 * r ^ (m + k))
      = (∑ k ∈ Finset.range n, (a (m + k)) ^ 2 * r ^ (m + k))
        + (a (m + n)) ^ 2 * r ^ (m + n) :=
  Finset.sum_range_succ _ _

/-- Energy tails grow with the horizon. -/
theorem discounted_energytail_mono {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (m n : ℕ) :
    (∑ k ∈ Finset.range n, (a (m + k)) ^ 2 * r ^ (m + k))
      ≤ ∑ k ∈ Finset.range (n + 1), (a (m + k)) ^ 2 * r ^ (m + k) := by
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (pow_nonneg hr _))

end DiscountedEnergyTailBounds
