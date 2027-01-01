import Mathlib
/-! # endpoint parity prefix count: generic core
Pool-exhaustion claim of critic-parked lean-e913876a1f33.
Critic steer: average/density lane, no pointwise conclusion.
Only generic interfaces. Identification links unproved,
neither open step established. -/
namespace CollatzConjecture.EndpointParityCountCore

theorem count_le (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) : a ≤ b ∧ 0 ≤ b := ⟨hb, le_trans ha hb⟩
theorem endpoint_mono (a b c : ℝ) (h : a ≤ b) : a + c ≤ b + c := by linarith
theorem endpoint_not_pointwise : ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.EndpointParityCountCore
