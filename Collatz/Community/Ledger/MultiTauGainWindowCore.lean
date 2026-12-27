import Mathlib
/- Multi-tau: gain-window slice. Exact union/gain data NOT
established. Abstract gain accounting only. Collatz not proved;
neither open step discharged. -/
namespace CollatzConjecture.MultiTauGainWindowCore
theorem gain_add_base {α : Type*} [DecidableEq α] (A W : Finset α) :
    (W \ A).card + (A ∩ W).card = W.card := by
  have hcard := Finset.card_sdiff (s := A) (t := W)
  have hle : (A ∩ W).card ≤ W.card := Finset.card_le_card Finset.inter_subset_right
  omega
theorem gain_le_window {α : Type*} [DecidableEq α] (A W : Finset α) :
    (W \ A).card ≤ W.card := Finset.card_le_card Finset.sdiff_subset
theorem gain_eq_zero_of_subset {α : Type*} [DecidableEq α] {A W : Finset α}
    (h : W ⊆ A) : W \ A = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr h
theorem union_card_le_add {α : Type*} [DecidableEq α] (A W : Finset α) :
    (A ∪ W).card ≤ A.card + W.card := Finset.card_union_le A W
theorem window_gain_mono {α : Type*} [DecidableEq α] {A W V : Finset α}
    (h : W ⊆ V) : (W \ A).card ≤ (V \ A).card :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff h (Finset.Subset.refl A))
end CollatzConjecture.MultiTauGainWindowCore
