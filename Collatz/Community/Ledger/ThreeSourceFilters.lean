import Collatz.Community.Ledger.CombinedSourceDeletion
import Collatz.Community.Ledger.MixedWordSourceCRT
import Collatz.Community.Ledger.MixedWordSourceShare

/-! The three certified support reductions omit disjoint sets of positive
    physical parents. Count their losses at one common cutoff. -/

namespace CollatzConjecture.ThreeSourceFilters

open Finset TriplingOneFamilySparseRequests
open SymmetricShare (sparseUpTo)
open CombinedSourceDeletion (allRemoved)
open MixedWordSourceShare (removed5755UpTo)

theorem base_incidence : MixedWordSourceFamily.Incidence 650602 107495424 := by
  intro r mem j s hit
  exact MixedWordSourceCRT.incident_at mem j s hit

theorem strong_incidence : MixedWordSourceFamily.Incidence 3304810 7962624 := by
  intro r mem j s hit
  exact MixedWordSourceCRT.incident_strong_at mem j s hit

theorem strict_base : ForwardSourceEquivalence.Support 30 650602 ∧ ¬MixedAffineSourceRule.Support 650602 := by
  obtain ⟨prior, gone⟩ := MixedWordSourceFamily.base_strict base_incidence
  exact ⟨prior, fun hit => Bool.noConfusion (gone.symm.trans hit)⟩

theorem third_cofinal (N : ℕ) :
    ∃ B, N < B ∧ ForwardSourceEquivalence.Support 30 B ∧ ¬MixedAffineSourceRule.Support B := by
  obtain ⟨B, large, prior, gone⟩ := MixedWordSourceFamily.cofinal_removed strong_incidence N
  exact ⟨B, large, prior, fun hit => Bool.noConfusion (gone.symm.trans hit)⟩

theorem third_share (X : ℕ) (large : 2^43 ≤ X) :
    (sparseUpTo X).card ≤ 18822*24*2^48*(removed5755UpTo X).card :=
  MixedWordSourceShare.original_positive_share strong_incidence X large

noncomputable def totalRemoved (X : ℕ) : Finset ℕ := by
  classical
  exact (sparseUpTo X).filter (fun B => ¬MixedAffineSourceRule.Support B)

private theorem distinct_count (X : ℕ) :
    (allRemoved X).card+(removed5755UpTo X).card ≤ (totalRemoved X).card := by
  classical
  have disjoint : Disjoint (allRemoved X) (removed5755UpTo X) := by
    apply Finset.disjoint_left.mpr
    intro B early late
    exact (mem_filter.mp early).2 (mem_filter.mp (mem_filter.mp late).1).2
  rw [← Finset.card_union_of_disjoint disjoint]
  apply Finset.card_le_card
  intro B mem
  rcases mem_union.mp mem with early | late
  · obtain ⟨old, gone⟩ := mem_filter.mp early
    exact mem_filter.mpr ⟨old, fun hit => gone (MixedAffineSourceRule.support_sub hit)⟩
  · obtain ⟨prior, _, gone⟩ := mem_filter.mp late
    obtain ⟨bounds, kept⟩ := mem_filter.mp prior
    have old := SourcePriceReduction.support_sub (ForwardSourceEquivalence.support_sub (limit := 30) kept)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨bounds, old⟩, fun hit => Bool.noConfusion (gone.symm.trans hit)⟩

theorem total_share (X : ℕ) (large : 2^60 ≤ X) :
    147457*(sparseUpTo X).card ≤ 18822*24*2^65*(totalRemoved X).card := by
  have earlier := CombinedSourceDeletion.combined_share X large
  have later := third_share X ((by decide +kernel : (2:ℕ)^43 ≤ 2^60).trans large)
  have both := Nat.add_le_add earlier (Nat.mul_le_mul_left 131072 later)
  calc
    _ = 16385*(sparseUpTo X).card+131072*(sparseUpTo X).card := by ring
    _ ≤ _ := both
    _ = 18822*24*2^65*((allRemoved X).card+(removed5755UpTo X).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (distinct_count X)

/-- The unchanged original one-family statement is equivalent to ordinary
    meetings only on the support left by all three filters. -/
theorem original_step_iff_final_meet :
    OneFamilyChainEndToEnd.StepOnS ↔
      ∀ B, 0 < B → MixedAffineSourceRule.Support B → TriplingUnpaidSparseResidual.Meet B :=
  MixedAffineSourceRule.original_step_iff_meet

#print axioms strict_base
#print axioms third_cofinal
#print axioms total_share
#print axioms original_step_iff_final_meet
end CollatzConjecture.ThreeSourceFilters
