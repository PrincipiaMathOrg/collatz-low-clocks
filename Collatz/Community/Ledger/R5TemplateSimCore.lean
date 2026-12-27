import Mathlib
/-! # R5 template simulation bypassed link: generic core
Pool-exhaustion claim of critic-parked/bypassed lean-71458c631ffb.
Critic steer disclosed: bypassed/average/census lane, no pointwise conclusion.
Only generic interfaces. Identification links unproved,
neither open step established. -/
namespace CollatzConjecture.R5TemplateSimCore

theorem template_affine (y : ℝ) (hy : 0 ≤ y) : 1 ≤ 1 + 243 * y ∧ 0 < 1 + 243 * y := by constructor <;> linarith
theorem template_mono (a b : ℝ) (h : a ≤ b) : 1 + 243 * a ≤ 1 + 243 * b := by linarith
theorem sim_not_pointwise : ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.R5TemplateSimCore
