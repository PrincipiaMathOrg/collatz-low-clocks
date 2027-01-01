import Mathlib
/-! # Parseval ceiling twisted sums: generic core
Pool-exhaustion claim of critic-parked lean-29d543229d57.
Critic steer: average/density lane, no pointwise conclusion.
Only generic interfaces. Identification links unproved,
neither open step established. -/
namespace CollatzConjecture.ParsevalCeilingCore

theorem sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
theorem rms_nonneg (a b : ℝ) : 0 ≤ a ^ 2 + b ^ 2 := by positivity
theorem ceiling_not_pointwise : ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.ParsevalCeilingCore
