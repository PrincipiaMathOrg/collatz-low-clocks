import Collatz.Community.Ledger.OneFamilyGuardedBoundaryLocation
import Collatz.Community.Ledger.OneFamilySparseRecordResidual

namespace CollatzConjecture.OneFamilySparseGuardedSection

open OneFamilyChainEndToEnd (V)
open OriginalSparseFirstFailure (Sparse upper)
open OneFamilyComponentMinimum (joined_step joined_label)
open TriplingFullHorizonResidual (Residual4)
open Row314CriticalTransfer (Valid Inv)
open Row314CriticalOriginal (old)
open Row314SharperInterval (A)

abbrev J := OneFamilyComponentMinimum.Joined

def e (c : ℕ) (s : Bool) : ℕ := if s then upper c else c

def Location (B : ℕ) : Prop :=
  ∃ (i : Fin 34) (j : ℕ), Row314BoardPublishedPartition.Outstanding i ∧
    B = 82 + 576 * ((Row314BoardChargePartition.cell i.castSucc).residue +
      (Row314BoardChargePartition.cell i.castSucc).stride * j)

/-- Finite paths at the two original strict thresholds. Each price comparison
uses its own rank and the same admissibility condition as its Below. -/
inductive Path (b B : ℕ) : ℕ → ℕ → Prop
  | ordinary {x y} (joined : J x y) : Path b B x y
  | symm {x y} (p : Path b B x y) : Path b B y x
  | trans {x y z} (p : Path b B x y) (q : Path b B y z) : Path b B x z
  | sparse {c} (hc : Valid c) (less : V c < V b) : Path b B c (upper c)
  | guarded {c} (hc : Valid c) (less : old c < old B) : Path b B c (upper c)

theorem path_refl (b B x : ℕ) : Path b B x x :=
  .ordinary ⟨0, 0, rfl⟩

theorem path_sound {b B x y : ℕ} {P : ℕ → Prop} (inv : Inv P)
    (sb : TriplingAgreementBelowWith V P b) (gb : Row314CommonRank.Below old P B)
    (h : Path b B x y) : P x ↔ P y := by
  induction h with
  | ordinary j => exact joined_label inv j
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | sparse v lt => exact sb _ v.1 v.2 lt
  | guarded v lt => exact gb _ v.1 v.2 lt

/-- A physical section using a single ordinary contact between the two chosen ends. -/
def Section : Prop :=
  ∀ b, 0 < b → Sparse b → Residual4 b →
  ∀ B, Valid B → Location B → B < A * b → old B < A * b → V b ≤ V B →
  ∀ s t, J (e b s) (e B t) →
    Path b B b (upper b) ∨ Path b B B (upper B)

private theorem has_true_end {P : ℕ → Prop} {c : ℕ}
    (bad : ¬TriplingOneFamilySparseRequests.Q P c) : ∃ s, P (e c s) := by
  classical
  by_cases lo : P c
  · exact ⟨false, lo⟩
  · by_cases hi : P (upper c)
    · exact ⟨true, hi⟩
    · exact False.elim (bad (iff_of_false lo hi))

/-- If each pair of candidate failures has a funded path on one buyer, the
original Sparse residual step follows. Conversely convergence gives an ordinary
path already at the Sparse buyer of every such pair. -/
theorem section_iff_step : Section ↔ OneFamilyResidual.StepOn Residual4 := by
  classical
  constructor
  · intro settle
    apply OneFamilySparseRecordResidual.records_iff_step.mp
    intro b pb sparse r4 _ slow
    let M := OneFamilySparsePrefixRecord.face b
    let P := OneFamilyComponentMinimum.Joined M
    have inv : Inv P := joined_step M
    by_contra bad
    have badb : ¬TriplingOneFamilySparseRequests.Q P b := bad
    have profile := TriplingOneFamilySparseRequests.sparse_profile sparse
    obtain ⟨B, valid, glow, badB, cheaper, _, _, _, loc⟩ :=
      OneFamilyGuardedBoundaryLocation.first_guarded inv profile badb
    have rank : V b ≤ V B := by
      apply le_of_not_gt
      intro lt
      exact badB (slow B valid.1 valid.2 lt)
    have phys : B ≤ old B := by
      have active : Row314CriticalTransfer.Active old B := ⟨valid, P, inv, glow, badB⟩
      rcases (Row314CriticalOriginal.two_original active).2 with eq | eq
      · rw [eq]
      · rw [eq]
        exact Nat.le_mul_of_pos_left _ Row314CriticalOriginal.lp
    obtain ⟨s, left⟩ := has_true_end badb
    obtain ⟨t, right⟩ := has_true_end badB
    have first : J M (e b s) := left
    have second : J M (e B t) := right
    have refl : J (e b s) (e b s) := ⟨0, 0, rfl⟩
    have back : J (e b s) M := (joined_label (joined_step (e b s)) first).mpr refl
    have contact : J (e b s) (e B t) := (joined_label (joined_step (e b s)) second).mp back
    rcases settle b pb sparse r4 B valid loc (by omega) cheaper rank s t contact with h | h
    · exact badb (path_sound inv slow glow h)
    · exact badB (path_sound inv slow glow h)
  · intro step b pb _ _ B _ _ _ _ _ _ _ _
    have all := TriplingFullHorizonResidual.r4_iff_collatz.mpr step
    have pu : 0 < upper b := by change 0 < 9 * b - 1; omega
    obtain ⟨h, hb⟩ := (reachesOne_iff_shortcut b).mp (all b pb)
    obtain ⟨k, hu⟩ := (reachesOne_iff_shortcut (upper b)).mp (all _ pu)
    exact Or.inl (.ordinary ⟨h, k, hb.trans hu.symm⟩)

theorem section_iff_global : Section ↔ ∀ n, 0 < n → ReachesOne n :=
  section_iff_step.trans TriplingFullHorizonResidual.r4_iff_collatz.symm

#print axioms path_refl
#print axioms path_sound
#print axioms section_iff_step
#print axioms section_iff_global

end CollatzConjecture.OneFamilySparseGuardedSection
