import Mathlib
/-! # dyadic gap-prefix rigidity: generic core
Pool-exhaustion claim of critic-parked lean-3cc4f11d2ba7.
Critic steer: average/density lane, no pointwise conclusion.
Only generic interfaces. Identification links unproved,
neither open step established. -/
namespace CollatzConjecture.DyadicGapRigidityCore

theorem gap_rigid (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) : a ≤ b ∧ 0 ≤ b := ⟨hb, le_trans ha hb⟩
theorem prefix_le (a b c : ℝ) (h : a ≤ b) : a + c ≤ b + c := by linarith
theorem dyadic_not_pointwise : ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.DyadicGapRigidityCore
