import Collatz.Community.Ledger.SourcePriceDeletionCRTDataB
import Collatz.Community.Ledger.SourcePriceDeletedShare
import Collatz.Community.Ledger.ForwardSourceShare
import Collatz.Community.Ledger.ForwardSourceEquivalence
import Collatz.Community.Ledger.SourcePriceOriginalWallet
import Collatz.Community.Ledger.SourcePricePaidShare

/-! Two strictly smaller request supports for positive Collatz convergence.
    The share counts here are counts of distinct physical parents. -/

namespace CollatzConjecture.CombinedSourceDeletion

open Finset TriplingOneFamilySparseRequests
open SourcePriceFamilySupport (Isolated)
open SourcePriceDeletedShare (removedUpTo)
open ForwardSourceShare (removed326UpTo)
open SymmetricShare (sparseUpTo)

theorem isolated : Isolated := fun _ member phase =>
  SourcePriceDeletionCRT.incident_rows member phase

theorem extension_isolated : ForwardSourceCofinal.Incidence := fun _ member j s hit =>
  SourcePriceDeletionCRT.incident_extension_at member j s hit

theorem first_cofinal (N : ℕ) :
    ∃ B, N < B ∧ TriplingMersenneSupport.S B ∧ ¬ SourcePriceReduction.Support B :=
  SourcePriceFamilySupport.cofinal_of_isolation isolated N

theorem second_cofinal (N : ℕ) :
    ∃ B, N < B ∧ SourcePriceReduction.Support B ∧ ¬ ForwardSourceEquivalence.Support 30 B := by
  obtain ⟨B, large, prior, absent⟩ := ForwardSourceCofinal.cofinal_removed extension_isolated N
  exact ⟨B, large, prior, fun hit => Bool.noConfusion (absent.symm.trans hit)⟩

theorem old_wallet_cofinal (N : ℕ) :
    ∃ B, N < B ∧ TriplingMersenneSupport.S B ∧
      ¬ SourcePriceReduction.Support B ∧ ¬ SourcePriceOriginalWallet.Remaining B := by
  obtain ⟨h, z, high, large, hz⟩ := SourcePriceDeletionFamily.cofinal_parameters N 101
  have old := SourcePriceFamilySupport.old_of_survival _
    (SourcePriceDeletionFamily.deleted_survives h z hz)
  have gone := SourcePriceFamilySupport.absent_of_isolation isolated (1394339*z)
  exact ⟨_, large, old, gone, SourcePriceOriginalWallet.excluded_of_coordinates high
    (SourcePriceDeletionFamily.center_coordinates h z hz).1 gone⟩

theorem first_share (X : ℕ) (large : 2^46 ≤ X) :
    (sparseUpTo X).card ≤ 18822*24*2^51*(removedUpTo X).card :=
  SourcePriceDeletedShare.positive_share_of_isolation isolated X large

theorem second_share (X : ℕ) (large : 2^60 ≤ X) :
    (sparseUpTo X).card ≤ 18822*24*2^65*(removed326UpTo X).card :=
  ForwardSourceShare.original_positive_share extension_isolated X large

/-- On this subprogression, both arms actually enter the original wallet by
    shortcut clock 117. The denominator includes every original sparse parent. -/
theorem old_wallet_share (X : ℕ) (large : 2^149 ≤ X) :
    (sparseUpTo X).card ≤ 18822*24*2^154*(SourcePricePaidShare.paidFamilyUpTo X).card :=
  SourcePricePaidShare.original_wallet_positive_share isolated X large

noncomputable def originalWalletRemoved (X : ℕ) : Finset ℕ := by
  classical
  exact (sparseUpTo X).filter (fun B => ¬SourcePriceOriginalWallet.Remaining B)

theorem original_wallet_removed_share (X : ℕ) (large : 2^149 ≤ X) :
    (sparseUpTo X).card ≤ 18822*24*2^154*(originalWalletRemoved X).card := by
  classical
  apply (old_wallet_share X large).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro B h
  obtain ⟨live, _, gone⟩ := SourcePricePaidShare.omitted_of_mem h
  have profile := sparse_profile live
  have cutoff := mem_range.mp (mem_filter.mp h).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, live⟩, gone⟩

theorem original_step_iff_remaining_old :
    OneFamilyChainEndToEnd.StepOnS ↔ SourcePriceOriginalWallet.RemainingStep :=
  OneFamilyPaperSourceRule.collatz_iff_stepOnS.symm.trans SourcePriceOriginalWallet.collatz_iff_remaining_step

noncomputable def allRemoved (X : ℕ) : Finset ℕ := by
  classical
  exact (sparseUpTo X).filter (fun B => ¬ ForwardSourceEquivalence.Support 30 B)

private theorem removed_count (X : ℕ) :
    (removedUpTo X).card + (removed326UpTo X).card ≤ (allRemoved X).card := by
  classical
  have disjoint : Disjoint (removedUpTo X) (removed326UpTo X) := by
    apply Finset.disjoint_left.mpr
    intro B h₁ h₂
    exact (mem_filter.mp h₁).2.2 (mem_filter.mp (mem_filter.mp h₂).1).2
  rw [← Finset.card_union_of_disjoint disjoint]
  apply Finset.card_le_card
  intro B mem
  rcases mem_union.mp mem with first | second
  · obtain ⟨range, old, gone⟩ := mem_filter.mp first
    have positive : 0 < B := by
      have profile := sparse_profile old
      omega
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨positive, ?_⟩, old⟩, ?_⟩
    · exact Nat.le_of_lt_succ (mem_range.mp range)
    · exact fun new => gone (ForwardSourceEquivalence.support_sub new)
  · obtain ⟨prior, _, gone⟩ := mem_filter.mp second
    obtain ⟨bounds, kept⟩ := mem_filter.mp prior
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨bounds, SourcePriceReduction.support_sub kept⟩,
      fun new => Bool.noConfusion (gone.symm.trans new)⟩

/-- The two numerators are disjoint. At a common cutoff their lower bounds add. -/
theorem combined_share (X : ℕ) (large : 2^60 ≤ X) :
    16385*(sparseUpTo X).card ≤ 18822*24*2^65*(allRemoved X).card := by
  have h₁ := first_share X ((by decide +kernel : (2:ℕ)^46 ≤ 2^60).trans large)
  have h₂ := second_share X large
  have bound := Nat.add_le_add (Nat.mul_le_mul_left 16384 h₁) h₂
  calc
    _ = 16384*(sparseUpTo X).card+(sparseUpTo X).card := by ring
    _ ≤ _ := bound
    _ = 18822*24*2^65*((removedUpTo X).card+(removed326UpTo X).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (removed_count X)

theorem original_step_iff_final_meet :
    OneFamilyChainEndToEnd.StepOnS ↔
      ∀ B, 0 < B → ForwardSourceEquivalence.Support 30 B → TriplingUnpaidSparseResidual.Meet B :=
  ForwardSourceEquivalence.original_step_iff_meet 30

#print axioms first_cofinal
#print axioms second_cofinal
#print axioms old_wallet_cofinal
#print axioms old_wallet_share
#print axioms original_wallet_removed_share
#print axioms combined_share
#print axioms original_step_iff_final_meet
end CollatzConjecture.CombinedSourceDeletion
