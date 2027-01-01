import Mathlib

/-! [lean-i] DiscountedResidueTailBounds: mod-three residue split of tails, nonnegativity, empty/one/zero forms, scaling
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedResidueTailBounds

open Finset


/-- A multiple-of-three-length tail splits into residue parts. -/
theorem discounted_residuetail_split {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range (3 * n), a (m + k) * r ^ (m + k))
      = (∑ k ∈ Finset.range n, a (m + 3 * k) * r ^ (m + 3 * k))
        + (∑ k ∈ Finset.range n, a (m + (3 * k + 1)) * r ^ (m + (3 * k + 1)))
        + ∑ k ∈ Finset.range n, a (m + (3 * k + 2)) * r ^ (m + (3 * k + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 3 * (n + 1) = (3 * n + 2) + 1 := by ring
    rw [h, Finset.sum_range_succ,
      show 3 * n + 2 = (3 * n + 1) + 1 from rfl, Finset.sum_range_succ,
      Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Tails of nonnegative coefficients are nonnegative. -/
theorem discounted_residuetail_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (m n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k) :=
  Finset.sum_nonneg fun k _ => mul_nonneg (ha _) (pow_nonneg hr _)

/-- The empty residue tail is zero. -/
theorem discounted_residuetail_empty {a : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 0, a (m + k) * r ^ (m + k)) = 0 := by
  simp

/-- A one-term residue tail is its first term. -/
theorem discounted_residuetail_one {a : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 1, a (m + k) * r ^ (m + k)) = a m * r ^ m := by
  simp

/-- Zero-coefficient residue tails sum to zero. -/
theorem discounted_residuetail_zero {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, (0 : ℝ) * r ^ (m + k)) = 0 := by
  simp

/-- Scaling coefficients scales a residue tail. -/
theorem discounted_residuetail_scale {a : ℕ → ℝ} {c r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, (c * a (m + k)) * r ^ (m + k))
      = c * ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end DiscountedResidueTailBounds
