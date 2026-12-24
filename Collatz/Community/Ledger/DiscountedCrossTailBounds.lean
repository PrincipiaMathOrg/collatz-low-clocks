import Mathlib

/-! [lean-i] DiscountedCrossTailBounds: cross-coefficient tails, nonnegativity, empty/one/zero forms, commutativity, scaling
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedCrossTailBounds

open Finset


/-- Cross tails of nonnegative coefficients are nonnegative. -/
theorem discounted_crosstail_nonneg {a b : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (m n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, a (m + k) * b (m + k) * r ^ (m + k) :=
  Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (ha _) (hb _)) (pow_nonneg hr _)

/-- The empty cross tail is zero. -/
theorem discounted_crosstail_empty {a b : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 0, a (m + k) * b (m + k) * r ^ (m + k)) = 0 := by
  simp

/-- A one-term cross tail. -/
theorem discounted_crosstail_one {a b : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 1, a (m + k) * b (m + k) * r ^ (m + k))
      = a m * b m * r ^ m := by
  simp

/-- Zero left coefficients kill a cross tail. -/
theorem discounted_crosstail_zero {b : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, (0 : ℝ) * b (m + k) * r ^ (m + k)) = 0 := by
  simp

/-- Cross tails commute in the coefficients. -/
theorem discounted_crosstail_comm {a b : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, a (m + k) * b (m + k) * r ^ (m + k))
      = ∑ k ∈ Finset.range n, b (m + k) * a (m + k) * r ^ (m + k) := by
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Scaling left coefficients scales a cross tail. -/
theorem discounted_crosstail_scale {a b : ℕ → ℝ} {c r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, (c * a (m + k)) * b (m + k) * r ^ (m + k))
      = c * ∑ k ∈ Finset.range n, a (m + k) * b (m + k) * r ^ (m + k) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end DiscountedCrossTailBounds
