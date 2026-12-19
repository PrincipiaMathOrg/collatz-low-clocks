import Mathlib

/-! [lean-i] Discounted perturbation bounds: additive perturbation identity,
absolute and uniform error bounds, zero, monotone, and scaling forms.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedPerturbationBounds

open Finset

/-- Adding a perturbation sequence adds its discounted sum. -/
theorem discounted_perturb_add {a e : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (a k + e k) * r ^ k)
      = (∑ k ∈ Finset.range n, a k * r ^ k)
        + ∑ k ∈ Finset.range n, e k * r ^ k := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The absolute perturbation effect is bounded termwise. -/
theorem discounted_perturb_abs_le {a e : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) :
    |(∑ k ∈ Finset.range n, (a k + e k) * r ^ k)
        - ∑ k ∈ Finset.range n, a k * r ^ k|
      ≤ ∑ k ∈ Finset.range n, |e k| * r ^ k := by
  rw [discounted_perturb_add, add_sub_cancel_left]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hr k)]

/-- A uniform perturbation bound gives a geometric error bound. -/
theorem discounted_perturb_abs_le_eps {a e : ℕ → ℝ} {r eps : ℝ}
    (hr : 0 ≤ r) (h : ∀ k, |e k| ≤ eps) (n : ℕ) :
    |(∑ k ∈ Finset.range n, (a k + e k) * r ^ k)
        - ∑ k ∈ Finset.range n, a k * r ^ k|
      ≤ eps * ∑ k ∈ Finset.range n, r ^ k := by
  refine le_trans (discounted_perturb_abs_le hr n) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (h k) (pow_nonneg hr k)

/-- Zero perturbation changes nothing. -/
theorem discounted_perturb_zero {a : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (a k + 0) * r ^ k)
      = ∑ k ∈ Finset.range n, a k * r ^ k := by
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A nonnegative perturbation increases the discounted sum. -/
theorem discounted_perturb_mono {a e : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (he : ∀ k, 0 ≤ e k) (n : ℕ) :
    (∑ k ∈ Finset.range n, a k * r ^ k)
      ≤ ∑ k ∈ Finset.range n, (a k + e k) * r ^ k := by
  apply Finset.sum_le_sum
  intro k _
  have h : 0 ≤ e k * r ^ k := mul_nonneg (he k) (pow_nonneg hr k)
  linarith [h]

/-- Scaling the perturbation scales its discounted sum. -/
theorem discounted_perturb_scale {a e : ℕ → ℝ} {r t : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, (a k + t * e k) * r ^ k)
      = (∑ k ∈ Finset.range n, a k * r ^ k)
        + t * ∑ k ∈ Finset.range n, e k * r ^ k := by
  rw [discounted_perturb_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

end DiscountedPerturbationBounds
