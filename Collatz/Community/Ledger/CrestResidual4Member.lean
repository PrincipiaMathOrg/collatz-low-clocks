import Collatz.Community.Ledger.BandCycleDichotomy
import Collatz.Community.Ledger.CrestResidual

/-! # A crest-ladder parent in `S ∩ Residual4`

`CrestResidual` restates the conjecture on `S ∩ Residual4` with the crest-ladder meeting family
`InFamAll` removed, and leaves open whether that removal on `Residual4` is non-empty. This file
exhibits one explicit parent that the removal deletes:
`B = 801985368826 = 10 + 144 * 5569342839` lies in `S` and in `Residual4`, and on row
`(18, 1676026, true)` of `CrestLadderFamily` with `m = 339925` its crest arm satisfies
`a + 1 = 2 * 10036136637` with `10036136637 ≡ 3^2 (mod 4)` (ladder height `j = 1`), so
`B ∈ CrestLadderFamily.InFam ⊆ InFamAll` and `T^21 B = T^21 (9B-1)`. Membership in `Residual4`
is certified as in `ResidualBandExcursionMember` by the misses of the lower arm (forward check,
bank word and pruned ancestor search).

Measured, not proved: among crest-ladder parents in `S` with `B` between `1e11` and `1e13`,
almost all (63 of 64 in one sample) lie in `Residual4`.

Connection to Collatz: by `CrestResidual.collatz_iff_meet_on_r4_off_crest`, the conjecture (the
content of noDivergentOrbit and noNontrivialCycle along the one-family route) holds iff every
parent of `S ∩ Residual4` outside `InFamAll` meets `9B-1`. The member below shows that this
residual is strictly smaller than the landed `S ∩ Residual4` hypothesis set of
`Residual4MergeForm.collatz_iff_meet_on_r4`. It is a restatement aid, not a closure. -/

namespace CollatzConjecture.CrestResidual4Member
open CollatzConjecture Function
open TriplingShortAncestorResidual

def idx : ℕ := 5569342839
def par : ℕ := 10+144*idx

theorem par_sparse : TriplingMersenneSupport.S par := by
  unfold TriplingMersenneSupport.S
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem lower_search_miss :
    search par (par.log2+1) par=false := by
  rw [←TriplingResidual4Witness.prunedSearch_eq]
  decide +kernel

private theorem lower_forward_miss :
    ResistantTwoBlockNative.forwardCheck par par=false := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem lower_bank_miss :
    TriplingExactWordDecision.bank par par=false := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem par_test4_miss : TriplingFullHorizonResidual.test4 idx=false := by
  have clock : TriplingSymmetricResidual.clock par=par.log2+1 := by decide
  have impMiss : TriplingExactWordDecision.improved idx=false := by
    unfold TriplingExactWordDecision.improved
    change ((ResistantTwoBlockNative.forwardCheck par par ||
      TriplingExactWordDecision.bank par par) &&
      (ResistantTwoBlockNative.forwardCheck par (9*par-1) ||
      TriplingExactWordDecision.bank par (6*par-1)))=false
    simp only [lower_forward_miss,lower_bank_miss,Bool.false_or,Bool.false_and]
  have extMiss : TriplingShortAncestorResidual.extended idx=false := by
    unfold TriplingShortAncestorResidual.extended
    change (TriplingExactWordDecision.improved idx ||
      (ResistantTwoBlockNative.forwardCheck par par &&
        shortAncestor par (9*par-1)))=false
    simp only [impMiss,lower_forward_miss,Bool.false_or,Bool.false_and]
  have pairMiss : TriplingSymmetricResidual.pairSearch idx=false := by
    unfold TriplingSymmetricResidual.pairSearch
    change (search par (TriplingSymmetricResidual.clock par) par &&
      search par (TriplingSymmetricResidual.clock par) (9*par-1))=false
    simp only [clock,lower_search_miss,Bool.false_and]
  have fullMiss : TriplingFullHorizonResidual.fullPair idx=false := by
    unfold TriplingFullHorizonResidual.fullPair
    change (search par (par.log2+1) par &&
      search par (par.log2+1) (9*par-1))=false
    simp only [lower_search_miss,Bool.false_and]
  simp only [TriplingFullHorizonResidual.test4,TriplingSymmetricResidual.test,
    extMiss,pairMiss,fullMiss,Bool.false_or]

theorem par_r4 : TriplingFullHorizonResidual.Residual4 par := by
  have i : par/144=idx := by decide
  unfold TriplingFullHorizonResidual.Residual4
  rw [i]
  exact par_test4_miss

set_option maxRecDepth 100000 in
theorem row_mem : ((18, 10+144*11639, true) : ℕ × ℕ × Bool) ∈ CrestLadderFamily.table := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem par_arm :
    CrestLadderFamily.arm 18 (10+144*11639) true 339925 + 1 = 2^1*10036136637 := by
  decide +kernel

/-- `par` lies on row `(18, 1676026, true)` of `CrestLadderFamily` with `m = 339925`, `j = 1`. -/
theorem par_inFam : CrestLadderFamily.InFam par :=
  ⟨(18, 10+144*11639, true), row_mem, 339925, 1, 10036136637, by decide, par_arm, by decide⟩

theorem par_inFamAll : CrestLadderFamilyDeep.InFamAll par := Or.inl par_inFam

/-- **Member.** `B = 801985368826` lies in `S ∩ Residual4 ∩ InFamAll`. -/
theorem member :
    TriplingMersenneSupport.S par ∧ TriplingFullHorizonResidual.Residual4 par ∧
      CrestLadderFamilyDeep.InFamAll par :=
  ⟨par_sparse, par_r4, par_inFamAll⟩

/-- Above the wallet threshold, so `Residual4` is not satisfied vacuously. -/
theorem par_large : 196609 ≤ par ∧ par = 801985368826 := by decide

/-- **The `Residual4`-form removal of `CrestResidual` is nonvacuous**: some positive parent of
`S ∩ Residual4` lies in `InFamAll`, so the hypothesis set of
`CrestResidual.collatz_iff_meet_on_r4_off_crest` is strictly smaller than `S ∩ Residual4`. -/
theorem r4_removal_nonvacuous :
    ∃ B, 0 < B ∧ TriplingMersenneSupport.S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
      CrestLadderFamilyDeep.InFamAll B :=
  ⟨par, by decide, member⟩

theorem r4_off_crest_strict :
    ¬ ∀ B, 0 < B → TriplingMersenneSupport.S B → TriplingFullHorizonResidual.Residual4 B →
      ¬ CrestLadderFamilyDeep.InFamAll B := by
  intro h
  obtain ⟨B, pB, hS, hR, hc⟩ := r4_removal_nonvacuous
  exact h B pB hS hR hc

/-- The member meets: `Meet B (9B-1)` from `famAll_meet`. -/
theorem par_meet : OriginalWalletGraph.Meet par (9*par-1) :=
  CrestLadderFamilyDeep.famAll_meet par_inFamAll

#print axioms member
#print axioms r4_removal_nonvacuous
#print axioms r4_off_crest_strict

end CollatzConjecture.CrestResidual4Member
