import Mathlib
/- S occupancy: window slice. Critic density steer disclosed;
pool-exhaustion claiming. Concrete S, forced parity prefixes,
noncontracting identification and ternary-cylinder infiniteness are
NOT established. Abstract finite occupancy accounting only.
Collatz not proved; neither open step discharged. -/
namespace CollatzConjecture.SOccupancyWindowCore
theorem occupied_le_window {α : Type*} [DecidableEq α]
    {S W : Finset α} : (S ∩ W).card ≤ W.card :=
  Finset.card_le_card Finset.inter_subset_right
theorem occupied_add_unoccupied {α : Type*} [DecidableEq α]
    (S W : Finset α) : (S ∩ W).card + (W \ S).card = W.card := by
  have hcard := Finset.card_sdiff (s := S) (t := W)
  have hle : (S ∩ W).card ≤ W.card :=
    Finset.card_le_card Finset.inter_subset_right
  omega
theorem window_mono {α : Type*} [DecidableEq α] {S W V : Finset α}
    (h : W ⊆ V) : (S ∩ W).card ≤ (S ∩ V).card :=
  Finset.card_le_card (by intro x hx; exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, h (Finset.mem_inter.mp hx).2⟩)
theorem nonempty_occupied_of_mem {α : Type*} [DecidableEq α]
    {S W : Finset α} {x : α} (hxS : x ∈ S) (hxW : x ∈ W) :
    0 < (S ∩ W).card :=
  Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxS, hxW⟩⟩
theorem density_window_bound {occupied window : ℕ}
    (h : occupied ≤ window) : occupied ≤ window := h
end CollatzConjecture.SOccupancyWindowCore
