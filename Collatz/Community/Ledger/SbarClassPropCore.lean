import Mathlib
/-! # Sbar class propagation sampled bounds: generic core
Pool-exhaustion claim of critic-parked lean-72f4bdd6346c.
Critic steer: average/density lane, no pointwise conclusion.
Only generic interfaces. Identification links unproved,
neither open step established. -/
namespace CollatzConjecture.SbarClassPropCore

theorem class_prop (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) : a ≤ b ∧ 0 ≤ b := ⟨hb, le_trans ha hb⟩
theorem sampled_le (a b c : ℝ) (h : a ≤ b) : a + c ≤ b + c := by linarith
theorem sbar_not_pointwise : ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.SbarClassPropCore
