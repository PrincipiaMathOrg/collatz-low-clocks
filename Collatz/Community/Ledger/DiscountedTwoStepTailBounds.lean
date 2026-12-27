import Mathlib

/-! [lean-i] DiscountedTwoStepTailBounds: two-step tail extension, nonnegativity, empty/one/zero forms, scaling
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedTwoStepTailBounds

open Finset


/-- Extending a tail by two steps adds the next two terms. -/
theorem discounted_twosteptail_eq {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), a (m + k) * r ^ (m + k))
      = (∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k))
        + a (m + n) * r ^ (m + n)
        + a (m + (n + 1)) * r ^ (m + (n + 1)) := by
  rw [show n + 2 = (n + 1) + 1 from rfl, Finset.sum_range_succ,
    Finset.sum_range_succ]

/-- Tails of nonnegative coefficients are nonnegative. -/
theorem discounted_twosteptail_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (m n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k) :=
  Finset.sum_nonneg fun k _ => mul_nonneg (ha _) (pow_nonneg hr _)

/-- The empty two-step tail is zero. -/
theorem discounted_twosteptail_empty {a : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 0, a (m + k) * r ^ (m + k)) = 0 := by
  simp

/-- A one-term two-step tail is its first term. -/
theorem discounted_twosteptail_one {a : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 1, a (m + k) * r ^ (m + k)) = a m * r ^ m := by
  simp

/-- Zero-coefficient two-step tails sum to zero. -/
theorem discounted_twosteptail_zero {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, (0 : ℝ) * r ^ (m + k)) = 0 := by
  simp

/-- Scaling coefficients scales a two-step tail. -/
theorem discounted_twosteptail_scale {a : ℕ → ℝ} {c r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, (c * a (m + k)) * r ^ (m + k))
      = c * ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end DiscountedTwoStepTailBounds
