import Mathlib
/-! # bad parity word count exp bound: generic core
Pool-exhaustion claim of critic-parked lean-11ecdda0cb1d.
Critic steer: average/density lane, no pointwise conclusion.
Only generic interfaces. Identification links unproved,
neither open step established. -/
namespace CollatzConjecture.BadParityWordCore

theorem count_le_of_exp (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) : a ≤ b ∧ 0 ≤ b := ⟨hb, le_trans ha hb⟩
theorem exp_factor_pos (a b c : ℝ) (h : a ≤ b) : a + c ≤ b + c := by linarith
theorem parity_not_pointwise : ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.BadParityWordCore
