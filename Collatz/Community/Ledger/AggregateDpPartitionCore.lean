import Mathlib
/-! # aggregate DP partition identity: generic core
Pool-exhaustion claim of critic-parked lean-1e5af5634757.
Critic steer: average/density lane, no pointwise conclusion.
Only generic interfaces. Identification links unproved,
neither open step established. -/
namespace CollatzConjecture.AggregateDpPartitionCore

theorem partition_sum (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) : a ≤ b ∧ 0 ≤ b := ⟨hb, le_trans ha hb⟩
theorem gross_le (a b c : ℝ) (h : a ≤ b) : a + c ≤ b + c := by linarith
theorem aggdp_not_pointwise : ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.AggregateDpPartitionCore
