import Mathlib
/- S occupancy: density-window slice. Critic density steer
disclosed; pool-exhaustion claiming. Concrete S/parity/cylinder
identification NOT established. Abstract occupancy accounting only.
Collatz not proved; neither open step discharged. -/
namespace CollatzConjecture.SOccupancyDensityWindowCore
theorem occupied_add_unoccupied {α : Type*} [DecidableEq α] (S W : Finset α) :
    (S ∩ W).card + (W \ S).card = W.card := by
  have hcard := Finset.card_sdiff (s := S) (t := W)
  have hle : (S ∩ W).card ≤ W.card := Finset.card_le_card Finset.inter_subset_right
  omega
theorem occupied_mono {α : Type*} [DecidableEq α] {S T W : Finset α}
    (h : S ⊆ T) : (S ∩ W).card ≤ (T ∩ W).card :=
  Finset.card_le_card (Finset.inter_subset_inter h (Finset.Subset.refl W))
theorem unoccupied_antitone {α : Type*} [DecidableEq α] {S T W : Finset α}
    (h : S ⊆ T) : (W \ T).card ≤ (W \ S).card :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl W) h)
theorem occupied_le_window {α : Type*} [DecidableEq α] (S W : Finset α) :
    (S ∩ W).card ≤ W.card := Finset.card_le_card Finset.inter_subset_right
theorem window_pos_of_occupied {α : Type*} [DecidableEq α] {S W : Finset α}
    (h : 0 < (S ∩ W).card) : 0 < W.card :=
  lt_of_lt_of_le h (occupied_le_window S W)
end CollatzConjecture.SOccupancyDensityWindowCore
