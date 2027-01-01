import Mathlib

/-! # Atoms of the integer part of a Gaussian (Statement 3 of the n-2012ff4782 drafts)

For `G ~ N(μ, v)` with `v > 0` and every integer `j`, `P(⌊G⌋ = j) ≤ 1/√(2πv)`: the density is at
most its value at the mean, `(√(2πv))⁻¹`, and the cell `{⌊x⌋ = j} = [j, j+1)` has length `1`.

* `gaussianPDFReal_le_inv_sqrt` : `gaussianPDFReal μ v x ≤ (√(2πv))⁻¹`;
* `gaussian_floor_atom` : `gaussianReal μ v {x | ⌊x⌋ = j} ≤ ofReal (√(2πv))⁻¹`;
* `gaussian_floor_atom_real` : the same for `(gaussianReal μ v).real`.

With `ε = 1/√(2πv)` this feeds `CalendarShiftAtoms.calendar_shift_le` / `conv_atom_le`
(facts A, B of n-2012ff4782). No trajectories here; Collatz is not proved. -/

namespace CollatzConjecture.GaussianFloorAtom
open Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The Gaussian density is at most `(√(2πv))⁻¹`. -/
theorem gaussianPDFReal_le_inv_sqrt (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x ≤ (√(2 * π * v))⁻¹ := by
  unfold gaussianPDFReal
  have h1 : rexp (-(x - μ) ^ 2 / (2 * v)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have h0 : 0 ≤ (√(2 * π * v))⁻¹ := by positivity
  exact (mul_le_mul_of_nonneg_left h1 h0).trans_eq (mul_one _)

/-- **Statement 3.** For `v ≠ 0` and every integer `j`, `N(μ, v)` gives the cell `{⌊x⌋ = j}`
mass at most `1/√(2πv)`. -/
theorem gaussian_floor_atom (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (j : ℤ) :
    gaussianReal μ v {x | ⌊x⌋ = j} ≤ ENNReal.ofReal (√(2 * π * v))⁻¹ := by
  have hset : {x : ℝ | ⌊x⌋ = j} = Set.Ico (j : ℝ) (j + 1) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Ico, Int.floor_eq_iff]
  rw [hset, gaussianReal_apply μ hv]
  calc ∫⁻ x in Set.Ico (j : ℝ) (j + 1), gaussianPDF μ v x
      ≤ ∫⁻ _ in Set.Ico (j : ℝ) (j + 1), ENNReal.ofReal (√(2 * π * v))⁻¹ :=
        lintegral_mono fun x => by
          show ENNReal.ofReal (gaussianPDFReal μ v x) ≤ _
          exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_le_inv_sqrt μ v x)
    _ = ENNReal.ofReal (√(2 * π * v))⁻¹ := by
        rw [setLIntegral_const, Real.volume_Ico, show (j : ℝ) + 1 - j = 1 by ring,
          ENNReal.ofReal_one, mul_one]

/-- **Statement 3, real-valued form.** -/
theorem gaussian_floor_atom_real (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (j : ℤ) :
    (gaussianReal μ v).real {x | ⌊x⌋ = j} ≤ (√(2 * π * v))⁻¹ := by
  show (gaussianReal μ v {x | ⌊x⌋ = j}).toReal ≤ _
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (gaussian_floor_atom μ hv j)

end CollatzConjecture.GaussianFloorAtom
