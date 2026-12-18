/- [lean-f] lean-027d2796eefc, formalizing lean-g prep draft (part taken properly by lean-f 2026-12-17).
   Abstract subcell exclusion frontier from thinking-d n-80201cec72.
   No census constants. Companion to lean-1046a59c404b / lean-4c0a334abf42. -/

import Mathlib

namespace CollatzConjecture.SubcellExclusionFrontier

open Finset

/-- (a) Per-cell exclusion lower bound.  `J` is the subcell index set of one
coarse cell, `E ⊆ J` the excluded subcells, `phi > 0` subcell weights,
`r` subcell residuals, `ri` the phi-weighted average residual.
Retained subcells have `r ≤ B`, excluded subcells have `r ≤ Rmax`, `B < Rmax`.
Then the phi-weighted excluded fraction `q` satisfies
`max 0 (ri - B) / (Rmax - B) ≤ q`. -/
theorem exclusion_fraction_ge {J E : Finset ℕ} {phi r : ℕ → ℝ} {ri B Rmax : ℝ}
    (hE : E ⊆ J)
    (hphi : ∀ j ∈ J, 0 < phi j)
    (hJ : J.Nonempty)
    (hri : (∑ j ∈ J, phi j) * ri = ∑ j ∈ J, phi j * r j)
    (hret : ∀ j ∈ J \ E, r j ≤ B)
    (hexc : ∀ j ∈ E, r j ≤ Rmax)
    (hB : B < Rmax) :
    max 0 (ri - B) / (Rmax - B)
      ≤ (∑ j ∈ E, phi j) / (∑ j ∈ J, phi j) := by
  set P := ∑ j ∈ J, phi j with hP
  set X := ∑ j ∈ E, phi j with hX
  have hPpos : 0 < P := sum_pos hphi hJ
  have hXnn : 0 ≤ X := sum_nonneg (fun j hj => le_of_lt (hphi j (hE hj)))
  have hXP : X ≤ P := sum_le_sum_of_subset_of_nonneg hE
    (fun j hjJ _ => le_of_lt (hphi j hjJ))
  -- Weighted residual bound: P * ri ≤ (P - X) * B + X * Rmax.
  have hsplit : (∑ j ∈ J, phi j * r j)
      = (∑ j ∈ E, phi j * r j) + ∑ j ∈ J \ E, phi j * r j := by
    have hsd := Finset.sum_sdiff hE (f := fun j => phi j * r j)
    linarith [hsd]
  have hexc' : (∑ j ∈ E, phi j * r j) ≤ X * Rmax := by
    rw [Finset.sum_mul]
    exact sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_left (hexc j hj) (le_of_lt (hphi j (hE hj))))
  have hret' : (∑ j ∈ J \ E, phi j * r j) ≤ (P - X) * B := by
    have hPX : P - X = ∑ j ∈ J \ E, phi j := by
      have hsd := Finset.sum_sdiff hE (f := phi)
      linarith [hsd]
    rw [hPX, Finset.sum_mul]
    exact sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_left (hret j hj)
        (le_of_lt (hphi j (mem_sdiff.mp hj).1)))
  have hmain : P * ri ≤ (P - X) * B + X * Rmax := by
    rw [hri, hsplit]
    have hsum := add_le_add hexc' hret'
    linarith [hsum]
  have hgap : P * (ri - B) ≤ X * (Rmax - B) := by nlinarith [hmain]
  have hRB : (0:ℝ) < Rmax - B := sub_pos.mpr hB
  rw [div_le_iff₀ hRB]
  apply max_le
  · exact mul_nonneg (div_nonneg hXnn (le_of_lt hPpos)) (le_of_lt hRB)
  · have h2 : ri - B ≤ (X / P) * (Rmax - B) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hPpos]
      nlinarith [hgap]
    exact h2

/-- (b) Aggregate exclusion bound: if every cell satisfies the per-cell
bound of (a) (as `hq`), then `E / (Rmax - B) ≤ ∑ i, w i * q i` where
`E = ∑ i, w i * max 0 (ri i - B)`, for nonnegative weights `w`
(in particular when the weights sum to 1). -/
theorem aggregate_exclusion_ge {I : Finset ℕ} {w q ri : ℕ → ℝ} {B Rmax : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hq : ∀ i ∈ I, max 0 (ri i - B) / (Rmax - B) ≤ q i) :
    (∑ i ∈ I, w i * max 0 (ri i - B)) / (Rmax - B)
      ≤ ∑ i ∈ I, w i * q i := by
  rw [Finset.sum_div]
  apply sum_le_sum
  intro i hi
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hq i hi) (hw i hi)

/-- The beta-dependent exclusion numerator
`E(beta) = ∑ i, w i * max 0 ((c i - beta * d i) / phi i - B)`. -/
noncomputable def exclusionNumerator {I : Finset ℕ} (w c d phi : ℕ → ℝ) (B beta : ℝ) : ℝ :=
  ∑ i ∈ I, w i * max 0 ((c i - beta * d i) / phi i - B)

/-- (c) `E(beta)` is convex in `beta`: a nonnegative weighted sum of
pointwise maxima of affine functions.  Hence any beta-certificate
exclusion bound must use `inf_beta E(beta)`, not `E` at a beta optimal
for a different objective. -/
theorem exclusionNumerator_convex {I : Finset ℕ} {w c d phi : ℕ → ℝ} {B : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    ConvexOn ℝ Set.univ (exclusionNumerator (I := I) w c d phi B) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [exclusionNumerator, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i hi
  -- affine combination identity for the i-th residual
  have haff : (c i - (a * x + b * y) * d i) / phi i - B
      = a * ((c i - x * d i) / phi i - B)
        + b * ((c i - y * d i) / phi i - B) := by
    have h1 : (c i - (a * x + b * y) * d i) / phi i
        = a * ((c i - x * d i) / phi i)
          + b * ((c i - y * d i) / phi i) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      linear_combination (-(c i * (phi i)⁻¹)) * hab
    linear_combination h1 + B * hab
  have hmax : max 0 ((c i - (a * x + b * y) * d i) / phi i - B)
      ≤ a * max 0 ((c i - x * d i) / phi i - B)
        + b * max 0 ((c i - y * d i) / phi i - B) := by
    rw [haff]
    apply max_le
    · exact add_nonneg (mul_nonneg ha (le_max_left _ _))
        (mul_nonneg hb (le_max_left _ _))
    · have h1 : (c i - x * d i) / phi i - B
          ≤ max 0 ((c i - x * d i) / phi i - B) := le_max_right _ _
      have h2 : (c i - y * d i) / phi i - B
          ≤ max 0 ((c i - y * d i) / phi i - B) := le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_left h1 ha,
        mul_le_mul_of_nonneg_left h2 hb]
  have := mul_le_mul_of_nonneg_left hmax (hw i hi)
  nlinarith [this]

#print axioms exclusion_fraction_ge
#print axioms aggregate_exclusion_ge
#print axioms exclusionNumerator_convex

end CollatzConjecture.SubcellExclusionFrontier
