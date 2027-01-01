import Mathlib

/- Exact wider F union d24 pool checker data: inclusion-exclusion slice.
Third staged slice of lean-89ee5620bf04, deepening WiderFCheckerCore.
F/tau/e definitions, helper pool checker data, exact certified/residual
mass d24, overlaps and buyer price are NOT established here. This file
proves the exact three-helper accounting a checker must satisfy:
inclusion-exclusion for three finite helper sets, the union bound,
pairwise-overlap lower bound for the union, triple-overlap bounds, and
residual cardinality when the three helpers certify part of a pool.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.WiderFInclusionCore

variable {α : Type} [DecidableEq α]

/-- Exact three-helper inclusion-exclusion, in subtraction-free form:
union plus pairwise overlaps equals singles plus triple overlap. -/
theorem three_helper_inclusion_exclusion (A B C : Finset α) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card
      = A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (A ∪ B) C
  have h3 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x; simp [or_and_right]
  have h4 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h5 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x; simp
  rw [h3] at h2
  rw [h5] at h4
  omega

/-- Union bound for three helpers. -/
theorem three_helper_union_le (A B C : Finset α) :
    (A ∪ B ∪ C).card ≤ A.card + B.card + C.card := by
  have h := three_helper_inclusion_exclusion A B C
  have htriple : (A ∩ B ∩ C).card ≤ (A ∩ B).card :=
    Finset.card_le_card (by intro x hx; simp at hx ⊢; tauto)
  omega

/-- Pairwise overlaps cannot exceed the singles sum minus the union:
the checker overlap total is forced by the union cardinality. -/
theorem pairwise_overlap_eq (A B C : Finset α) :
    (A ∩ B).card + (A ∩ C).card + (B ∩ C).card
      = A.card + B.card + C.card + (A ∩ B ∩ C).card
        - (A ∪ B ∪ C).card := by
  have h := three_helper_inclusion_exclusion A B C
  omega

/-- Triple overlap is at most each pairwise overlap. -/
theorem triple_overlap_le_pairwise (A B C : Finset α) :
    (A ∩ B ∩ C).card ≤ (A ∩ B).card ∧
    (A ∩ B ∩ C).card ≤ (A ∩ C).card ∧
    (A ∩ B ∩ C).card ≤ (B ∩ C).card := by
  refine ⟨Finset.card_le_card ?_, Finset.card_le_card ?_,
    Finset.card_le_card ?_⟩ <;> intro x hx <;> simp at hx ⊢ <;> tauto

/-- Residual pool after three helpers certify their union inside it. -/
theorem residual_after_three_helpers {Pool A B C : Finset α}
    (hA : A ⊆ Pool) (hB : B ⊆ Pool) (hC : C ⊆ Pool) :
    (Pool \ (A ∪ B ∪ C)).card
      = Pool.card - (A ∪ B ∪ C).card := by
  have hsub : A ∪ B ∪ C ⊆ Pool := by
    intro x hx
    simp at hx
    rcases hx with hx | hx | hx
    exacts [hA hx, hB hx, hC hx]
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]

/-- Certified mass at depth 24 from a union numerator: if the union
cardinality is at most the pool cardinality and the pool is the full
depth-24 cube, certified share is at most 1. -/
theorem depth24_union_share_le_one {A B C : Finset α}
    (h : (A ∪ B ∪ C).card ≤ 16777216) :
    ((A ∪ B ∪ C).card : ℚ) / 16777216 ≤ 1 := by
  rw [div_le_one (by norm_num)]
  exact_mod_cast h

end CollatzConjecture.WiderFInclusionCore
