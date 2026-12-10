import Collatz.Community.Ledger.BandCycleDichotomy

/-! # An explicit ResidualBand member above the wallet, failing by a B² excursion of 9B−1

`B = 929127497050 = 10 + 144·6452274285` satisfies `196609 ≤ B`, `S B` (sparse support),
`Residual4 B`, and its upper arm `9B−1` exceeds `B^2` at shortcut step 155 before ever reaching the
wallet `196609·y ≤ B` (`big_member`). Hence `B ∈ ResidualBand` through the Excursion half of
`BandCycleDichotomy`. (Its lower arm pays at step 173; no cycle is involved.)

Consequence for part m-f3191c395625: the statement "membership in `S` (with `Residual4`) forbids a
`B^2` excursion of `9B−1` before the wallet" is false, so `StepOn ResidualBand` cannot be shrunk
by excluding excursions on `S`. General lemmas: `forwardBand_false_of_excursion`,
`band_of_upper_excursion` (`Residual4 B` plus an upper-arm excursion gives `ResidualBand B`). -/

namespace CollatzConjecture.ResidualBandExcursionMember
open CollatzConjecture CollatzConjecture.TriplingForwardBandResidual Function
open TriplingShortAncestorResidual

theorem forwardBand_false_of_excursion {B x : ℕ} (h : BandCycleDichotomy.Excursion B x) :
    forwardBand B (B^2) x = false := by
  obtain ⟨j0, hj0, hpre⟩ := h
  cases hb : forwardBand B (B^2) x with
  | false => rfl
  | true =>
    obtain ⟨j, hcap, hw⟩ := (forwardBand_iff B (B^2) x).mp hb
    obtain ⟨hp, hc⟩ := hw
    by_cases hlt : j < j0
    · have := (hpre j hlt).2
      omega
    · have := hcap j0 (by omega)
      omega

theorem band_of_upper_excursion {B : ℕ} (h4 : TriplingFullHorizonResidual.Residual4 B)
    (h : BandCycleDichotomy.Excursion B (9*B-1)) : ResidualBand B := by
  refine ⟨h4, ?_⟩
  unfold bandPair
  rw [forwardBand_false_of_excursion h]
  simp

def bigIndex : ℕ := 6452274285
def bigParent : ℕ := 10+144*bigIndex

theorem big_sparse : TriplingMersenneSupport.S bigParent := by
  unfold TriplingMersenneSupport.S
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem lower_search_miss :
    search bigParent (bigParent.log2+1) bigParent=false := by
  rw [←TriplingResidual4Witness.prunedSearch_eq]
  decide +kernel

private theorem lower_forward_miss :
    ResistantTwoBlockNative.forwardCheck bigParent bigParent=false := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem lower_bank_miss :
    TriplingExactWordDecision.bank bigParent bigParent=false := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem big_test4_miss : TriplingFullHorizonResidual.test4 bigIndex=false := by
  have clock : TriplingSymmetricResidual.clock bigParent=bigParent.log2+1 := by decide
  have impMiss : TriplingExactWordDecision.improved bigIndex=false := by
    unfold TriplingExactWordDecision.improved
    change ((ResistantTwoBlockNative.forwardCheck bigParent bigParent ||
      TriplingExactWordDecision.bank bigParent bigParent) &&
      (ResistantTwoBlockNative.forwardCheck bigParent (9*bigParent-1) ||
      TriplingExactWordDecision.bank bigParent (6*bigParent-1)))=false
    simp only [lower_forward_miss,lower_bank_miss,Bool.false_or,Bool.false_and]
  have extMiss : TriplingShortAncestorResidual.extended bigIndex=false := by
    unfold TriplingShortAncestorResidual.extended
    change (TriplingExactWordDecision.improved bigIndex ||
      (ResistantTwoBlockNative.forwardCheck bigParent bigParent &&
        shortAncestor bigParent (9*bigParent-1)))=false
    simp only [impMiss,lower_forward_miss,Bool.false_or,Bool.false_and]
  have pairMiss : TriplingSymmetricResidual.pairSearch bigIndex=false := by
    unfold TriplingSymmetricResidual.pairSearch
    change (search bigParent (TriplingSymmetricResidual.clock bigParent) bigParent &&
      search bigParent (TriplingSymmetricResidual.clock bigParent) (9*bigParent-1))=false
    simp only [clock,lower_search_miss,Bool.false_and]
  have fullMiss : TriplingFullHorizonResidual.fullPair bigIndex=false := by
    unfold TriplingFullHorizonResidual.fullPair
    change (search bigParent (bigParent.log2+1) bigParent &&
      search bigParent (bigParent.log2+1) (9*bigParent-1))=false
    simp only [lower_search_miss,Bool.false_and]
  simp only [TriplingFullHorizonResidual.test4,TriplingSymmetricResidual.test,
    extMiss,pairMiss,fullMiss,Bool.false_or]

theorem big_r4 : TriplingFullHorizonResidual.Residual4 bigParent := by
  have idx : bigParent/144=bigIndex := by decide
  unfold TriplingFullHorizonResidual.Residual4
  rw [idx]
  exact big_test4_miss

set_option maxRecDepth 8192 in
theorem big_excursion : BandCycleDichotomy.Excursion bigParent (9*bigParent-1) := by
  refine ⟨155, by decide +kernel, ?_⟩
  decide +kernel

/-- A parent above the wallet threshold, in `S ∩ Residual4`, whose upper arm `9B-1` exceeds `B^2`
before ever paying; hence it lies in `ResidualBand`. -/
theorem big_member :
    196609 ≤ bigParent ∧ TriplingMersenneSupport.S bigParent ∧ ResidualBand bigParent ∧
      BandCycleDichotomy.Excursion bigParent (9*bigParent-1) :=
  ⟨by decide, big_sparse, band_of_upper_excursion big_r4 big_excursion, big_excursion⟩

end CollatzConjecture.ResidualBandExcursionMember
