import Mathlib
/- Wider F: residual-depth slice. Checker/exact mass/price NOT
established. Abstract residual accounting only. Collatz not proved;
neither open step discharged. -/
namespace CollatzConjecture.WiderFResidualDepthCore
theorem residual_antitone {α : Type*} [DecidableEq α] {Pool U V : Finset α}
    (h : U ⊆ V) : Pool \ V ⊆ Pool \ U := Finset.sdiff_subset_sdiff (Finset.Subset.refl Pool) h
theorem residual_card_antitone {α : Type*} [DecidableEq α] {Pool U V : Finset α}
    (h : U ⊆ V) : (Pool \ V).card ≤ (Pool \ U).card :=
  Finset.card_le_card (residual_antitone h)
theorem certified_mono {α : Type*} [DecidableEq α] {U V : Finset α}
    (h : U ⊆ V) : U.card ≤ V.card := Finset.card_le_card h
theorem depth24_residual_le {residual : ℕ} (h : residual ≤ 2 ^ 24) :
    residual ≤ 16777216 := by norm_num at h ⊢; exact h
theorem overlap_le_each {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∩ B).card ≤ A.card ∧ (A ∩ B).card ≤ B.card :=
  ⟨Finset.card_le_card Finset.inter_subset_left,
   Finset.card_le_card Finset.inter_subset_right⟩
end CollatzConjecture.WiderFResidualDepthCore
