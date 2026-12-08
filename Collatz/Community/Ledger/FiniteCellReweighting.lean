import Mathlib

/-!
# Finite cell-preserving reweighting
Exact finite algebra for the character-marginal obstruction.
All centering, positivity and normalization assumptions are explicit.
No assertions about a limiting Collatz law or prime-distribution transfer are used.
-/

namespace CollatzConjecture.FiniteCellReweighting

open scoped BigOperators

variable {I C : Type*} [Fintype I] [DecidableEq C]

/-- Mass of one cell, including cells of mass zero. -/
def cellMass (c : I → C) (w : I → ℝ) (a : C) : ℝ :=
  ∑ i, if c i = a then w i else 0

/-- The centered mark on a union of cells. -/
def residual (c : I → C) (g : I → ℝ) (m : C → ℝ) (A : Finset C) (i : I) : ℝ :=
  if c i ∈ A then g i - m (c i) else 0

/-- The new weight on the same sample point. -/
def tiltedWeight (c : I → C) (w g : I → ℝ) (m : C → ℝ)
    (A : Finset C) (ε : ℝ) (i : I) : ℝ :=
  w i * (1 + ε * residual c g m A i)

/-- A cell-measurable test groups exactly by cell masses. -/
theorem sum_cell_test [Fintype C] (c : I → C) (w : I → ℝ) (h : C → ℝ) :
    (∑ i, w i * h (c i)) = ∑ a, cellMass c w a * h a := by
  classical
  calc
    (∑ i, w i * h (c i)) =
        ∑ i, ∑ a : C, if c i = a then w i * h a else 0 := by simp
    _ = ∑ a : C, ∑ i, if c i = a then w i * h a else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ a, cellMass c w a * h a := by
      apply Finset.sum_congr rfl
      intro a _
      unfold cellMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp_all

/-- Centering in every cell also centers the selected residual in every cell. -/
theorem residual_cell_zero (c : I → C) (w g : I → ℝ) (m : C → ℝ)
    (A : Finset C)
    (hcenter : ∀ a, (∑ i, if c i = a then w i * (g i - m a) else 0) = 0)
    (a : C) :
    cellMass c (fun i => w i * residual c g m A i) a = 0 := by
  classical
  unfold cellMass
  by_cases ha : a ∈ A
  · calc
      (∑ i, if c i = a then w i * residual c g m A i else 0) =
          ∑ i, if c i = a then w i * (g i - m a) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : c i = a <;> simp [hi, residual, ha]
      _ = 0 := hcenter a
  · apply Finset.sum_eq_zero
    intro i _
    by_cases hi : c i = a <;> simp [hi, residual, ha]

/-- Every cell mass is exactly preserved by the tilt. -/
theorem tilted_cell_mass (c : I → C) (w g : I → ℝ) (m : C → ℝ)
    (A : Finset C) (ε : ℝ)
    (hcenter : ∀ a, (∑ i, if c i = a then w i * (g i - m a) else 0) = 0)
    (a : C) :
    cellMass c (tiltedWeight c w g m A ε) a = cellMass c w a := by
  classical
  have hz := residual_cell_zero c w g m A hcenter a
  unfold cellMass at *
  calc
    (∑ i, if c i = a then tiltedWeight c w g m A ε i else 0) =
        ∑ i, ((if c i = a then w i else 0) +
          ε * (if c i = a then w i * residual c g m A i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : c i = a <;> simp [hi, tiltedWeight]; ring
    _ = (∑ i, if c i = a then w i else 0) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz]
      ring

/-- Every test determined by the cell label is exactly preserved. -/
theorem tilted_cell_test [Fintype C] (c : I → C) (w g : I → ℝ) (m : C → ℝ)
    (A : Finset C) (ε : ℝ)
    (hcenter : ∀ a, (∑ i, if c i = a then w i * (g i - m a) else 0) = 0)
    (h : C → ℝ) :
    (∑ i, tiltedWeight c w g m A ε i * h (c i)) = ∑ i, w i * h (c i) := by
  rw [sum_cell_test c (tiltedWeight c w g m A ε) h, sum_cell_test c w h]
  apply Finset.sum_congr rfl
  intro a _
  rw [tilted_cell_mass c w g m A ε hcenter a]

/-- In particular the total mass is preserved, without dividing by any cell mass. -/
theorem tilted_total_mass [Fintype C] (c : I → C) (w g : I → ℝ) (m : C → ℝ)
    (A : Finset C) (ε : ℝ)
    (hcenter : ∀ a, (∑ i, if c i = a then w i * (g i - m a) else 0) = 0) :
    (∑ i, tiltedWeight c w g m A ε i) = ∑ i, w i := by
  simpa using tilted_cell_test c w g m A ε hcenter (fun _ => 1)

/-- The residual pairs to zero with every cell-measurable test. -/
theorem residual_cell_test_zero [Fintype C] (c : I → C) (w g : I → ℝ) (m : C → ℝ)
    (A : Finset C)
    (hcenter : ∀ a, (∑ i, if c i = a then w i * (g i - m a) else 0) = 0)
    (h : C → ℝ) :
    (∑ i, (w i * residual c g m A i) * h (c i)) = 0 := by
  rw [sum_cell_test]
  apply Finset.sum_eq_zero
  intro a _
  rw [residual_cell_zero c w g m A hcenter a, zero_mul]

/-- The exact change in the marked sum is the selected weighted square sum. -/
theorem tilted_marked_sum [Fintype C] (c : I → C) (w g : I → ℝ) (m : C → ℝ)
    (A : Finset C) (ε : ℝ)
    (hcenter : ∀ a, (∑ i, if c i = a then w i * (g i - m a) else 0) = 0) :
    (∑ i, tiltedWeight c w g m A ε i * g i) =
      (∑ i, w i * g i) +
        ε * ∑ i, if c i ∈ A then w i * (g i - m (c i)) ^ 2 else 0 := by
  have hsplit :
      (∑ i, (w i * residual c g m A i) * g i) =
        (∑ i, if c i ∈ A then w i * (g i - m (c i)) ^ 2 else 0) +
        ∑ i, (w i * residual c g m A i) * m (c i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : c i ∈ A <;> simp [residual, hi]; ring
  rw [residual_cell_test_zero c w g m A hcenter m, add_zero] at hsplit
  calc
    (∑ i, tiltedWeight c w g m A ε i * g i) =
        ∑ i, (w i * g i + ε * ((w i * residual c g m A i) * g i)) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold tiltedWeight
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsplit]

omit [Fintype I] in
/-- Admissible perturbations preserve nonnegativity pointwise. -/
theorem tiltedWeight_nonneg (c : I → C) (w g : I → ℝ) (m : C → ℝ)
    (A : Finset C) (ε : ℝ) (i : I) (hw : 0 ≤ w i)
    (hε : |ε * residual c g m A i| ≤ 1) :
    0 ≤ tiltedWeight c w g m A ε i := by
  unfold tiltedWeight
  apply mul_nonneg hw
  have hlow := (abs_le.mp hε).1
  linarith

/-- Nonnegative normalized weights remain nonnegative and normalized. -/
theorem tilted_probability_weights [Fintype C] (c : I → C) (w g : I → ℝ) (m : C → ℝ)
    (A : Finset C) (ε : ℝ)
    (hcenter : ∀ a, (∑ i, if c i = a then w i * (g i - m a) else 0) = 0)
    (hw : ∀ i, 0 ≤ w i) (hnorm : (∑ i, w i) = 1)
    (hε : ∀ i, |ε * residual c g m A i| ≤ 1) :
    (∀ i, 0 ≤ tiltedWeight c w g m A ε i) ∧
      (∑ i, tiltedWeight c w g m A ε i) = 1 := by
  constructor
  · intro i
    exact tiltedWeight_nonneg c w g m A ε i (hw i) (hε i)
  · rw [tilted_total_mass c w g m A ε hcenter, hnorm]

/-- The finite between-cell variance, when w is a probability weight. -/
def variance (w v : I → ℝ) : ℝ :=
  (∑ i, w i * (v i) ^ 2) - (∑ i, w i * v i) ^ 2

variable [DecidableEq I]

/-- Change just one coordinate of the mean family. -/
def bump (v : I → ℝ) (i₀ : I) (d : ℝ) (i : I) : ℝ :=
  v i + if i = i₀ then d else 0

theorem bump_mean (w v : I → ℝ) (i₀ : I) (d : ℝ) :
    (∑ i, w i * bump v i₀ d i) = (∑ i, w i * v i) + w i₀ * d := by
  classical
  calc
    (∑ i, w i * bump v i₀ d i) =
        ∑ i, (w i * v i + if i = i₀ then w i₀ * d else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = i₀ <;> simp [bump, hi]; ring
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem bump_square_sum (w v : I → ℝ) (i₀ : I) (d : ℝ) :
    (∑ i, w i * (bump v i₀ d i) ^ 2) =
      (∑ i, w i * (v i) ^ 2) + (2 * w i₀ * v i₀ * d + w i₀ * d ^ 2) := by
  classical
  calc
    (∑ i, w i * (bump v i₀ d i) ^ 2) =
        ∑ i, (w i * (v i) ^ 2 +
          if i = i₀ then 2 * w i₀ * v i₀ * d + w i₀ * d ^ 2 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = i₀ <;> simp [bump, hi]; ring
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- Exact single-coordinate variance change. The algebra needs no normalization. -/
theorem variance_bump (w v : I → ℝ) (i₀ : I) (d : ℝ) :
    variance w (bump v i₀ d) =
      variance w v + 2 * w i₀ * (v i₀ - ∑ i, w i * v i) * d +
        w i₀ * (1 - w i₀) * d ^ 2 := by
  unfold variance
  rw [bump_square_sum, bump_mean]
  ring

/-- The linear changes cancel in the average of the two opposite perturbations. -/
theorem symmetric_variance_increment (w v : I → ℝ) (i₀ : I) (d : ℝ) :
    (variance w (bump v i₀ d) + variance w (bump v i₀ (-d))) / 2 =
      variance w v + w i₀ * (1 - w i₀) * d ^ 2 := by
  rw [variance_bump, variance_bump]
  ring

/-- For probability weights the symmetric increment is nonnegative. -/
theorem variance_le_symmetric_average (w v : I → ℝ) (i₀ : I) (d : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hnorm : (∑ i, w i) = 1) :
    variance w v ≤
      (variance w (bump v i₀ d) + variance w (bump v i₀ (-d))) / 2 := by
  have hle : w i₀ ≤ ∑ i, w i :=
    Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ i₀)
  rw [hnorm] at hle
  have hinc : 0 ≤ w i₀ * (1 - w i₀) * d ^ 2 :=
    mul_nonneg (mul_nonneg (hw i₀) (sub_nonneg.mpr hle)) (sq_nonneg d)
  rw [symmetric_variance_increment]
  linarith

end CollatzConjecture.FiniteCellReweighting
