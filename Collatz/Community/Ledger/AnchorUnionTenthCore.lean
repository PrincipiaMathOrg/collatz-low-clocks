import Collatz.Community.Ledger.AnchorUnionNinthCore

namespace AnchorUnionTenthCore

/-- Tenth staged slice, anchor family cover
(lean-5c6af686802e): mask union accounting. The union of
two mask families has card at most the sum of cards, at
least each card, and complement inside a universe of
card `N` has card `N - card`. Concrete centres, masks,
owner and marked price unproved; neither open step
discharged, Collatz not proved. -/
theorem union_card_bounds {α : Type*} [DecidableEq α]
    (A B : Finset α) :
    A.card ≤ (A ∪ B).card ∧ B.card ≤ (A ∪ B).card ∧
    (A ∪ B).card ≤ A.card + B.card := by
  refine ⟨Finset.card_le_card Finset.subset_union_left,
    Finset.card_le_card Finset.subset_union_right,
    Finset.card_union_le A B⟩

theorem compl_card {α : Type*} [DecidableEq α]
    (U A : Finset α) (h : A ⊆ U) :
    (U \ A).card + A.card = U.card := by
  have h1 := Finset.card_sdiff (s := A) (t := U)
  rw [Finset.inter_eq_left.mpr h] at h1
  have h2 := Finset.card_le_card h
  omega

theorem covered_of_compl_eq_zero {α : Type*} [DecidableEq α]
    (U A : Finset α) (h : A ⊆ U) (hc : (U \ A).card = 0) :
    A = U := by
  have h1 := compl_card U A h
  have h2 : A.card = U.card := by omega
  exact Finset.eq_of_subset_of_card_le h (by omega)

theorem package {α : Type*} [DecidableEq α]
    (U A B : Finset α) (h : A ∪ B ⊆ U) :
    (A ∪ B).card ≤ A.card + B.card ∧
    (U \ (A ∪ B)).card + (A ∪ B).card = U.card :=
  ⟨Finset.card_union_le A B, compl_card U (A ∪ B) h⟩

end AnchorUnionTenthCore
