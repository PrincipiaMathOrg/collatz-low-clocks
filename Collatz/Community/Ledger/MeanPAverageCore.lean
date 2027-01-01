import Mathlib
/-! # MEAN-P exact averagings tail: generic core
Pool-exhaustion claim of critic-parked lean-6e500f7d4e7d.
Critic steer: average/density lane, no pointwise conclusion.
Only generic interfaces. Identification links unproved,
neither open step established. -/
namespace CollatzConjecture.MeanPAverageCore

theorem mean_two (a b : ℝ) : (a + b) / 2 + (a + b) / 2 = a + b := by ring
theorem count_pos {n : ℕ} (h : 0 < n) : 1 ≤ n := h
theorem average_not_pointwise : ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.MeanPAverageCore
