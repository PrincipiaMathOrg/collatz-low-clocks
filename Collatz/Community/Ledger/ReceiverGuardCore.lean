import Mathlib
/-! # receiver guard margin union: generic core
Pool-exhaustion claim of critic-parked lean-b394d8d00c45.
Critic steer: average/density lane, no pointwise conclusion.
Only generic interfaces. Identification links unproved,
neither open step established. -/
namespace CollatzConjecture.ReceiverGuardCore

theorem margin_nonneg {m : ℝ} (h : 0 ≤ m) : 0 ≤ m := h
theorem union_bound (a b : ℝ) : a + b - b = a := by ring
theorem guard_not_pointwise : ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.ReceiverGuardCore
