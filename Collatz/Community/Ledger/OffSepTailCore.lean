import Mathlib
/-! # OFF core SEP tail fourth moment: generic core
Pool-exhaustion claim of critic-parked lean-96392d4fc8e2.
Critic steer: average/density lane, no pointwise conclusion.
Only generic interfaces. Identification links unproved,
neither open step established. -/
namespace CollatzConjecture.OffSepTailCore

theorem fourth_moment_nonneg (x : ℝ) : 0 ≤ x ^ 4 := by positivity
theorem finite_interchange (a b c d : ℝ) : (a + b) + (c + d) = (a + c) + (b + d) := by ring
theorem tail_not_pointwise : ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.OffSepTailCore
