import Collatz.Community.Ledger.BandCycleDichotomy

/-! A gap-three ladder member in `S ∩ Residual4` whose arms merge far above `B/K`.
`B = 10+144k`, `k = 9744455604`, `4+27k = 2^(16+9)*7841` (`h = 16`, `w = 7841`, ladder `K = 1`).
`T^37 B = T^37 (9B-1)` and every earlier iterate of both arms exceeds `B/196609`.

Connection to Collatz: this is a partial result, not a proof of the conjecture. It exhibits one concrete gap-three ladder member in `S ∩ Residual4` whose arms of `B` and `9B-1` merge at clock 37, giving the callback `P B <-> P (9B-1)` for that single `B` only, an example relevant to the sparse-Below step of the `noDivergentOrbit` / `noNontrivialCycle` chain. -/

namespace CollatzConjecture.LadderMemberR4
open CollatzConjecture Function
open TriplingShortAncestorResidual

def idx : ℕ := 9744455604
def par : ℕ := 10+144*idx

theorem phase : 4+27*idx = 2^(16+9)*7841 := by decide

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

set_option maxRecDepth 8192 in
theorem par_merge : shortcutStep^[37] par = shortcutStep^[37] (9*par-1) := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem par_merge_above :
    par < shortcutStep^[37] par ∧
    ∀ i < 37, par < 196609*shortcutStep^[i] par ∧ par < 196609*shortcutStep^[i] (9*par-1) := by
  decide +kernel

/-- Gap-three ladder member in `S ∩ Residual4`: the arms of `B` and `9B-1` merge at clock 37 at a
value above `B` itself, and no iterate of either arm before that is at most `B/196609`. -/
theorem ladder_member :
    196609 ≤ par ∧ TriplingMersenneSupport.S par ∧ TriplingFullHorizonResidual.Residual4 par ∧
      shortcutStep^[37] par = shortcutStep^[37] (9*par-1) ∧ par < shortcutStep^[37] par ∧
      ∀ i < 37, par < 196609*shortcutStep^[i] par ∧ par < 196609*shortcutStep^[i] (9*par-1) :=
  ⟨by decide, par_sparse, par_r4, par_merge, par_merge_above.1, par_merge_above.2⟩

#print axioms ladder_member
end CollatzConjecture.LadderMemberR4
