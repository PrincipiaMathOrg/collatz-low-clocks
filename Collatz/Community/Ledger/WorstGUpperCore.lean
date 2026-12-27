import Mathlib
/-! # worst-G upper bound H-scan: generic core
Pool-exhaustion claim of critic-parked lean-f17c54d47d9f.
Critic steer: average/density lane, no pointwise conclusion.
Only generic interfaces. Identification links unproved,
neither open step established. -/
namespace CollatzConjecture.WorstGUpperCore

theorem worst_le (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) : a ≤ b ∧ 0 ≤ b := ⟨hb, le_trans ha hb⟩
theorem scan_mono (a b c : ℝ) (h : a ≤ b) : a + c ≤ b + c := by linarith
theorem worstg_not_pointwise : ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.WorstGUpperCore
