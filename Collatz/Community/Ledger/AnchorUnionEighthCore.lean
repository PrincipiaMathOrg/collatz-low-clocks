import Mathlib
/- Anchor: union eighth slice. Concrete centres/masks/owner NOT established. Abstract union accounting only.
Collatz not proved; neither open step discharged. -/
namespace CollatzConjecture.AnchorUnionEighthCore

theorem union_card_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
theorem union_inter_card {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
  Finset.card_union_add_card_inter A B
theorem subset_union_card {α : Type*} [DecidableEq α] {A B : Finset α} (h : A ⊆ B) :
    (A ∪ B).card = B.card := by rw [Finset.union_eq_right.mpr h]
theorem three_union_le {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A ∪ B ∪ C).card ≤ A.card + B.card + C.card := by
  have h1 := Finset.card_union_le (A ∪ B) C
  have h2 := Finset.card_union_le A B
  omega
theorem owner_complement_le {α : Type*} [DecidableEq α] (Pool A : Finset α) :
    (Pool \ A).card ≤ Pool.card :=
  Finset.card_le_card Finset.sdiff_subset
end CollatzConjecture.AnchorUnionEighthCore
