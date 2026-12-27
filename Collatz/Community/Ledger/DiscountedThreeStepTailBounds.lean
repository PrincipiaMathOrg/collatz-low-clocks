import Mathlib

/-! [lean-i] DiscountedThreeStepTailBounds: three-step tail extension, nonnegativity, empty/one/zero forms, scaling
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedThreeStepTailBounds

open Finset


/-- Extending a tail by three steps adds the next three terms. -/
theorem discounted_threesteptail_eq {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range (n + 3), a (m + k) * r ^ (m + k))
      = (∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k))
        + a (m + n) * r ^ (m + n)
        + a (m + (n + 1)) * r ^ (m + (n + 1))
        + a (m + (n + 2)) * r ^ (m + (n + 2)) := by
  rw [show n + 3 = (n + 2) + 1 from rfl, Finset.sum_range_succ,
    show n + 2 = (n + 1) + 1 from rfl, Finset.sum_range_succ,
    Finset.sum_range_succ]

/-- Tails of nonnegative coefficients are nonnegative. -/
theorem discounted_threesteptail_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (m n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k) :=
  Finset.sum_nonneg fun k _ => mul_nonneg (ha _) (pow_nonneg hr _)

/-- The empty three-step tail is zero. -/
theorem discounted_threesteptail_empty {a : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 0, a (m + k) * r ^ (m + k)) = 0 := by
  simp

/-- A one-term three-step tail is its first term. -/
theorem discounted_threesteptail_one {a : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 1, a (m + k) * r ^ (m + k)) = a m * r ^ m := by
  simp

/-- Zero-coefficient three-step tails sum to zero. -/
theorem discounted_threesteptail_zero {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, (0 : ℝ) * r ^ (m + k)) = 0 := by
  simp

/-- Scaling coefficients scales a three-step tail. -/
theorem discounted_threesteptail_scale {a : ℕ → ℝ} {c r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, (c * a (m + k)) * r ^ (m + k))
      = c * ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end DiscountedThreeStepTailBounds
