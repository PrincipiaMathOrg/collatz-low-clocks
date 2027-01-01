import Mathlib
/- S occupancy: window eighth slice; critic density steer disclosed, pool-exhaustion claiming. Concrete S identification NOT established. Abstract occupancy accounting only.
Collatz not proved; neither open step discharged. -/
namespace CollatzConjecture.SOccupancyWindowEighthCore

theorem occupancy_le {α : Type*} [DecidableEq α] {S Pool : Finset α}
    (h : S ⊆ Pool) : S.card ≤ Pool.card := Finset.card_le_card h
theorem complement_le {α : Type*} [DecidableEq α] (Pool S : Finset α) :
    (Pool \ S).card ≤ Pool.card := Finset.card_le_card Finset.sdiff_subset
theorem union_occupancy_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
theorem window_count_le {n B : ℕ} (h : n ≤ B) : n + n ≤ 2 * B := by omega
theorem density_num_le {num den B : ℕ} (h : num ≤ B) (hd : den ≤ B) :
    num + den ≤ 2 * B := by omega
end CollatzConjecture.SOccupancyWindowEighthCore
