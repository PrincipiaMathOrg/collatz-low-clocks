import Mathlib.Data.Nat.Basic

namespace CollatzConjecture.HeightOneSignedBallotBudget

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-- The larger of the two gates for every native signed endpoint. -/
theorem upper_gate :
    9 * 2^2131 * 769^30000 ≤ (2:ℕ)^50000 * 256^30000 := by decide +kernel

theorem lower_gate :
    2^2131 * 769^30000 ≤ (2:ℕ)^50000 * 256^30000 := by
  exact le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 9))) upper_gate

/-- The exact 106-endpoint multiplicity leaves this many bits of saving. -/
theorem weighted_budget :
    2^1377 * 37778931862957157515264 * 5^50000 ≤
      ((3:ℕ)^30000 * 2^20000) * 2^50000 := by decide +kernel

theorem fraction_of_weighted {count : ℕ}
    (h : (3^30000 * 2^20000) * count ≤ 37778931862957157515264 * 5^50000) :
    2^1377 * count ≤ 2^50000 := by
  have pos : 0 < (3:ℕ)^30000 * 2^20000 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  refine Nat.le_of_mul_le_mul_left ?_ pos
  calc
    _ = 2^1377 * ((3^30000 * 2^20000) * count) := Nat.mul_left_comm (3^30000 * 2^20000) (2^1377) count
    _ ≤ 2^1377 * (37778931862957157515264 * 5^50000) := Nat.mul_le_mul_left _ h
    _ = (2^1377 * 37778931862957157515264) * 5^50000 := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := weighted_budget

#print axioms upper_gate
#print axioms lower_gate
#print axioms weighted_budget
#print axioms fraction_of_weighted
end CollatzConjecture.HeightOneSignedBallotBudget
