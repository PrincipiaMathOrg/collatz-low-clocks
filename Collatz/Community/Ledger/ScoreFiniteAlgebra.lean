import Mathlib

/-! lean-7d9a7f9c4224 (lean-g). Spherical / Dawid-Sebastiani /
energy / variogram / PIT finite algebra, thinking-f audit notes
n-b13d7661a2, n-bd7b47c904, n-21ec4ff96b, n-cb2e75eda8,
n-1ad22fa32f. Abstract finite examples only; persistence, gamma,
StepOnS NOT established. Scores are named explicitly: different
proper scores penalise rare exit mass differently. -/

namespace ScoreFiniteAlgebra

/-- Binary forecast norm squared at p = 3/5. -/
theorem binary_norm2 : (3 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2 = 13 / 25 := by
  norm_num

/-- Spherical score ratio event/none at p = 3/5 is 3/2 (the common
norm denominator cancels). -/
theorem spherical_ratio : (3 / 5 : ℝ) / (2 / 5 : ℝ) = 3 / 2 := by
  norm_num

/-- Expected spherical score squared: truth p = q = 3/5 gives
13/25, beating p = 1/2 giving 1/2, in this finite example. -/
theorem spherical_truth_wins : (1 / 2 : ℝ) < 13 / 25 := by
  norm_num

theorem log_two_lt_three_half : Real.log 2 < 3 / 2 := by
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

theorem log_two_gt_three_eighth : (3 / 8 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  linarith

/-- Dawid-Sebastiani score up to a constant, lower better. -/
noncomputable def dsScore (miss sigma : ℝ) : ℝ :=
  (miss / sigma) ^ 2 + 2 * Real.log sigma

/-- DS at miss 2: wide sigma = 2 beats narrow sigma = 1 (4). -/
theorem ds_miss_two_wide_wins : dsScore 2 2 < dsScore 2 1 := by
  unfold dsScore
  have h := log_two_lt_three_half
  simp [Real.log_one]
  linarith

/-- DS at miss 1: narrow sigma = 1 beats wide sigma = 2. -/
theorem ds_miss_one_narrow_wins : dsScore 1 1 < dsScore 1 2 := by
  unfold dsScore
  have h := log_two_gt_three_eighth
  simp [Real.log_one]
  linarith

/-- Energy score of the equiprobable two-point forecast {0, 10}
at y = 0: E|X| - (1/2) E|X - X'| = 5 - 5/2 = 5/2. -/
theorem energy_two_point :
    ((|0 - 0| + |10 - 0|) / 2 : ℝ)
      - (1 / 2) * ((|0 - 0| + |0 - 10| + |10 - 0| + |10 - 10|) / 4)
      = 5 / 2 := by
  norm_num

/-- Energy score of the mean-matched point forecast at 5, y = 0. -/
theorem energy_point_five : |(5 : ℝ) - 0| = 5 := by
  norm_num

/-- Half-variogram of perfectly correlated {0,10} pairs is 0,
while independent pairs with the same marginals give 25. -/
theorem variogram_corr :
    ((1 / 2) * (((0 - 0) ^ 2 + (10 - 10) ^ 2) / 2) : ℝ) = 0 := by
  norm_num

theorem variogram_indep :
    ((1 / 2) * (((0 - 0) ^ 2 + (0 - 10) ^ 2
      + (10 - 0) ^ 2 + (10 - 10) ^ 2) / 4) : ℝ) = 25 := by
  norm_num

/-- PIT atoms for a binary forecast with masses 3/5, 2/5:
randomized PIT interval lengths equal the atom masses and
sum to 1. -/
theorem pit_atoms : (3 / 5 : ℝ) + 2 / 5 = 1 := by
  norm_num

end ScoreFiniteAlgebra

#print axioms ScoreFiniteAlgebra.ds_miss_two_wide_wins
#print axioms ScoreFiniteAlgebra.energy_two_point
