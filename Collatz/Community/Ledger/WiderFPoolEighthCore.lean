import Mathlib
/- Wider F: pool eighth slice. Checker/exact mass/price NOT established. Abstract pool accounting only.
Collatz not proved; neither open step discharged. -/
namespace CollatzConjecture.WiderFPoolEighthCore

theorem pool_sdiff_card_le {α : Type*} [DecidableEq α] (Pool U : Finset α) :
    (Pool \ U).card ≤ Pool.card := Finset.card_le_card Finset.sdiff_subset
theorem pool_union_le {α : Type*} [DecidableEq α] (Pool U : Finset α) :
    (Pool ∪ U).card ≤ Pool.card + U.card := Finset.card_union_le Pool U
theorem depth24_bound {n : ℕ} (h : n ≤ 2 ^ 24) : n ≤ 16777216 := by
  norm_num at h ⊢; exact h
theorem residual_mono {α : Type*} [DecidableEq α] {Pool U V : Finset α}
    (h : U ⊆ V) : (Pool \ V).card ≤ (Pool \ U).card :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl Pool) h)
theorem certified_le_pool {α : Type*} [DecidableEq α] {U Pool : Finset α}
    (h : U ⊆ Pool) : U.card ≤ Pool.card := Finset.card_le_card h
end CollatzConjecture.WiderFPoolEighthCore
