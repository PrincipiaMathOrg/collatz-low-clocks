import Mathlib
/-! # shell recursion model A exponent: generic core
Pool-exhaustion claim of critic-parked lean-7b07eb173d66.
Critic steer: average/density lane, no pointwise conclusion.
Only generic interfaces. Identification links unproved,
neither open step established. -/
namespace CollatzConjecture.ShellRecursionCore

theorem recursion_step (e a : ℝ) : 3/7 * e + 6/7 * a - 6/7 * a = 3/7 * e := by ring
theorem exponent_ge {h : ℝ} (hh : 1 ≤ h) : 1 ≤ h := hh
theorem shell_not_pointwise : ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.ShellRecursionCore
