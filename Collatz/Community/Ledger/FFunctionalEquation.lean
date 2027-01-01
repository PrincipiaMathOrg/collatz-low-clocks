import Mathlib

/-!
F functional equation / rotation series conditional core
(part lean-a23c84574168).

Exact conditional interface: given the functional equation
`F δ = 2c * F (δ + α) - c * g δ` for all `δ` (the `V⁻` harmonicity
input, explicit hypothesis), iteration gives the finite rotation series
`F δ = (2c)^n * F (δ + nα) - c * Σ_{k<n} (2c)^k * g (δ + kα)`, and
dividing by `(2c)^n` (for `c ≠ 0`) gives the backward form whose limit
is the stated series. The definitions of `F`, `g`, `V`, and harmonicity
itself are explicit unproved inputs. Conditional interface only.
-/

namespace CollatzConjecture.FFunctionalEquation

open Finset

/-- Finite rotation series from the functional equation. -/
theorem rotation_series_finite (F g : ℝ → ℝ) (c α : ℝ)
    (hFE : ∀ δ, F δ = 2 * c * F (δ + α) - c * g δ) :
    ∀ (n : ℕ) (δ : ℝ),
      F δ = (2 * c) ^ n * F (δ + n * α)
        - c * ∑ k ∈ Finset.range n, (2 * c) ^ k * g (δ + k * α) := by
  intro n
  induction n with
  | zero => intro δ; simp
  | succ m ih =>
      intro δ
      rw [hFE δ, ih (δ + α), Finset.sum_range_succ']
      have hδ : δ + α + m * α = δ + (m + 1 : ℕ) * α := by
        push_cast
        ring
      rw [hδ]
      have hsum : (∑ k ∈ Finset.range m, (2 * c) ^ (k + 1) * g (δ + ((k + 1 : ℕ) : ℝ) * α))
          = ∑ k ∈ Finset.range m, (2 * c) * ((2 * c) ^ k * g (δ + α + k * α)) := by
        apply Finset.sum_congr rfl
        intro k _
        have harg : δ + ((k + 1 : ℕ) : ℝ) * α = δ + α + k * α := by
          push_cast
          ring
        rw [harg, pow_succ]
        ring
      have hsum2 : (∑ k ∈ Finset.range m, (2 * c) * ((2 * c) ^ k * g (δ + α + k * α)))
          = 2 * ∑ k ∈ Finset.range m, c * ((2 * c) ^ k * g (δ + α + k * α)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hsum, hsum2, ← Finset.mul_sum]
      ring

/-- Backward form: for `c ≠ 0`, dividing the finite series by `(2c)^n`
expresses `F (δ + nα)` through `F δ` and the rotation sum. -/
theorem rotation_series_backward (F g : ℝ → ℝ) (c α : ℝ) (hc : c ≠ 0)
    (hFE : ∀ δ, F δ = 2 * c * F (δ + α) - c * g δ) (n : ℕ) (δ : ℝ) :
    F (δ + n * α)
      = ((2 * c) ^ n)⁻¹
          * (F δ + c * ∑ k ∈ Finset.range n, (2 * c) ^ k * g (δ + k * α)) := by
  have h := rotation_series_finite F g c α hFE n δ
  have h2c : (2 * c) ≠ 0 := mul_ne_zero (by norm_num) hc
  have hpow : (2 * c) ^ n ≠ 0 := pow_ne_zero n h2c
  have hmul : (2 * c) ^ n * F (δ + n * α)
      = F δ + c * ∑ k ∈ Finset.range n, (2 * c) ^ k * g (δ + k * α) := by
    linarith [h]
  calc F (δ + n * α) = ((2 * c) ^ n)⁻¹ * ((2 * c) ^ n * F (δ + n * α)) := by
        rw [inv_mul_cancel_left₀ hpow]
    _ = ((2 * c) ^ n)⁻¹
          * (F δ + c * ∑ k ∈ Finset.range n, (2 * c) ^ k * g (δ + k * α)) := by
        rw [hmul]

/-- Alpha/u arithmetic from the goal: `α + u = 1`, `q = u / α`,
`c = u * q^(-α)` in the algebraic form `α * q = u` (for `α ≠ 0`). -/
theorem alpha_mul_q {α u : ℝ} (hα : α ≠ 0) :
    α * (u / α) = u := by
  field_simp

/-- If `α + u = 1` and `0 < α`, `0 < u`, then `α < 1` and `u < 1`. -/
theorem alpha_u_lt_one {α u : ℝ} (h : α + u = 1) (hα : 0 < α)
    (hu : 0 < u) : α < 1 ∧ u < 1 := by
  constructor <;> linarith

end CollatzConjecture.FFunctionalEquation
