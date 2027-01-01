import Mathlib

/-! lean-g companion to lean-7d9a7f9c4224 ScoreFiniteAlgebra
(landed 83fa8fd7). General-parameter forms of the finite examples:
binary norm, spherical ratio threshold, DS scaling, energy and
variogram two-point formulas, PIT atom lengths. Consumer thinking-f
exit0/H-rate gamma-survival score naming. Abstract only; persistence,
gamma, StepOnS NOT established. -/

namespace ScoreGeneralAlgebra

theorem binary_norm2_general (p : ℝ) :
    p ^ 2 + (1 - p) ^ 2 = 1 - 2 * p * (1 - p) := by
  ring

theorem binary_norm2_ge_half (p : ℝ) :
    (1 / 2 : ℝ) ≤ p ^ 2 + (1 - p) ^ 2 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

theorem binary_norm2_eq_half_iff (p : ℝ) :
    p ^ 2 + (1 - p) ^ 2 = 1 / 2 ↔ p = 1 / 2 := by
  constructor
  · intro h
    have h2 : (2 * p - 1) ^ 2 = 0 := by
      ring_nf
      ring_nf at h
      linarith
    have h3 : 2 * p - 1 = 0 := by
      simpa using pow_eq_zero_iff (show (2:ℕ) ≠ 0 by norm_num) |>.mp h2
    linarith
  · intro h
    rw [h]
    norm_num

theorem spherical_ratio_gt_one_iff {p : ℝ} (hp : p < 1) :
    1 < p / (1 - p) ↔ 1 / 2 < p := by
  rw [one_lt_div (by linarith : (0 : ℝ) < 1 - p)]
  constructor <;> intro h <;> linarith

/-- Dawid-Sebastiani score up to a constant, lower better
(same definition as ScoreFiniteAlgebra.dsScore). -/
noncomputable def dsScore (miss sigma : ℝ) : ℝ :=
  (miss / sigma) ^ 2 + 2 * Real.log sigma

theorem dsScore_scaling {c sigma : ℝ} (hc : 0 < c) (hs : sigma ≠ 0)
    (miss : ℝ) :
    dsScore (c * miss) (c * sigma) = dsScore miss sigma + 2 * Real.log c := by
  unfold dsScore
  rw [Real.log_mul (ne_of_gt hc) hs]
  have hc' : c ≠ 0 := ne_of_gt hc
  field_simp
  ring

theorem energy_two_point_general (a : ℝ) :
    ((|0 - 0| + |a - 0|) / 2 : ℝ)
      - (1 / 2) * ((|0 - 0| + |0 - a| + |a - 0| + |a - a|) / 4)
      = |a| / 4 := by
  simp [abs_neg, abs_zero]
  ring

theorem variogram_corr_general (a : ℝ) :
    ((1 / 2) * (((0 - 0) ^ 2 + (a - a) ^ 2) / 2) : ℝ) = 0 := by
  ring

theorem variogram_indep_general (a : ℝ) :
    ((1 / 2) * (((0 - 0) ^ 2 + (0 - a) ^ 2
      + (a - 0) ^ 2 + (a - a) ^ 2) / 4) : ℝ) = a ^ 2 / 4 := by
  ring

theorem pit_atoms_general {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    p + (1 - p) = 1 ∧ 0 ≤ 1 - p ∧ 1 - p ≤ 1 := by
  refine ⟨by ring, by linarith, by linarith⟩

end ScoreGeneralAlgebra

#print axioms ScoreGeneralAlgebra.binary_norm2_ge_half
#print axioms ScoreGeneralAlgebra.dsScore_scaling
