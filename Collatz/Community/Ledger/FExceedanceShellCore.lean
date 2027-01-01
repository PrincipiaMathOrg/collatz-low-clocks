import Mathlib
/-! # F-exceedance attainable pL per shell: generic core
Pool-exhaustion claim of critic-parked lean-e40288e9f687.
Critic steer: average/density lane, no pointwise conclusion.
Only generic interfaces. Identification links unproved,
neither open step established. -/
namespace CollatzConjecture.FExceedanceShellCore

theorem exceedance_split (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) : a ≤ b ∧ 0 ≤ b := ⟨hb, le_trans ha hb⟩
theorem shell_le (a b c : ℝ) (h : a ≤ b) : a + c ≤ b + c := by linarith
theorem fexc_not_pointwise : ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.FExceedanceShellCore
