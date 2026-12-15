import Collatz.Community.Ledger.OriginalPairSparseInheritance
import Collatz.Community.Ledger.OriginalPairSparseCounterexample
import Collatz.Community.Ledger.OriginalSparseGapMeetingRealization
import Collatz.Community.Ledger.OriginalGapTwoMeetingDescent
import Collatz.Community.Ledger.TriplingForwardBandResidual

/-! # Original sparse meetings inside the published fourth residual

The counterexample to forward sparse inheritance survives the historical
test on both parents. A separate exact member of the gap-two phase has
both sparse memberships and a first ordinary meeting of the original
arms inside the historical time window, with the original parent still
in the fourth residual. -/

namespace CollatzConjecture.OriginalSparseMeetingResidualWitness

open Function
open TriplingMersenneSupport (S)
open OriginalPairSparseInheritance (B C Y)
open TriplingFullHorizonResidual (Residual4)
open TriplingShortAncestorResidual (search shortAncestor reverse_search_eq)
open TriplingResidual4Witness (prunedSearch prunedSearch_eq)
open TowerClockChart (FirstPair)

private theorem residual_of_upper {b k : ℕ} (row : 10+144*k=b)
    (clock : TriplingSymmetricResidual.clock b=b.log2+1)
    (fw : ResistantTwoBlockNative.forwardCheck b (9*b-1)=false)
    (bank : TriplingExactWordDecision.bank b (6*b-1)=false)
    (inverse : prunedSearch b (b.log2+1) (9*b-1)=false) : Residual4 b := by
  have inv : search b (b.log2+1) (9*b-1)=false := by rw [←prunedSearch_eq];exact inverse
  have short : shortAncestor b (9*b-1)=false := by rw [←reverse_search_eq];exact inv
  change TriplingFullHorizonResidual.test4 (b/144)=false
  rw [show b/144=k by omega]
  delta TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
  dsimp only
  simp only [row,clock,fw,bank,inv,short,Bool.or_false,Bool.and_false]

private theorem first_succ {x y k z : ℕ} (before : shortcutStep^[k] x≠shortcutStep^[k] y)
    (low : shortcutStep^[k+1] x=z) (high : shortcutStep^[k+1] y=z) :
    FirstPair x y (k+1) z := by
  refine ⟨low,high,?_⟩
  intro j hj eq
  apply before
  rw [show k=(k-j)+j by omega,iterate_add_apply,iterate_add_apply,eq]

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem base_residual : Residual4 (B 0) := by
  change Residual4 752650655633290
  apply residual_of_upper (k:=5226740664120) (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem base_child_residual : Residual4 (C 0) := by
  change Residual4 1860495089914
  apply residual_of_upper (k:=12920104791) (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The first future forward wallet visits occur after the bit horizon of 50. -/
theorem base_wallet : let b:=B 0
    b.log2+1=50 ∧ shortcutStep^[56] b=2950012121 ∧
    shortcutStep^[67] (9*b-1)=3150232670 ∧
    196609*2950012121≤b ∧ 196609*3150232670≤b ∧
    (∀ i : Fin 56, b<196609*shortcutStep^[i.val] b) ∧
    (∀ i : Fin 67, b<196609*shortcutStep^[i.val] (9*b-1)) := by decide +kernel

/-- At the failed sparse inheritance example both parents lie inside the
historical residual, and the original arms still reach their first equal
ordinary iterate. -/
theorem base_meeting : S (B 0) ∧ Residual4 (B 0) ∧ ¬S (C 0) ∧ Residual4 (C 0) ∧
    FirstPair (B 0) (9*B 0-1) 269 2 := by
  exact ⟨OriginalPairSparseInheritance.unequal_tests.1,base_residual,
    OriginalPairSparseCounterexample.smaller_not_sparse,base_child_residual,
    first_succ (k:=268) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

def parameter : ℕ := 1710864

theorem phase_residual : Residual4 (B parameter) := by
  change Residual4 1464407339271940738954
  apply residual_of_upper (k:=10169495411610699576) (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem phase_sources : S (B parameter) ∧ S (C parameter) := by
  apply OriginalPairSparseInheritance.both_of_live
  apply (FullHorizonOccupancy.live_iff_drops (by decide : 0<Y parameter)).mpr
  decide +kernel

/-- The strictly smaller returned sparse parent also survives the old test.
Its two arms first reach the same value fifteen steps earlier. -/
theorem phase_child : Residual4 (C parameter) ∧
    FirstPair (C parameter) (9*C parameter-1) 33 13224361959094958462 := by
  constructor
  · change Residual4 3619903396027441402
    apply residual_of_upper (k:=25138218027968343) (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · exact first_succ (k:=32) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The structured h=14 phase occurs on an actual pair of sparse physical
parents with the larger parent inside the published historical residual. -/
theorem phase_meeting :
    S (B parameter) ∧ S (C parameter) ∧ Residual4 (B parameter) ∧
    OriginalSparseGapMeetingRealization.gapBase parameter+3=2^14*78645633927107 ∧
    (3^12*78645633927107)%256=147 ∧
    TowerClockChart.FirstPair (B parameter) (9*B parameter-1) 48 13224361959094958462 ∧
    (B parameter).log2+1=71 ∧ B parameter<196609*13224361959094958462 := by
  exact ⟨phase_sources.1,phase_sources.2,phase_residual,by decide +kernel,by decide +kernel,
    first_succ (k:=47) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

#print axioms base_meeting
#print axioms phase_meeting
#print axioms phase_child
end CollatzConjecture.OriginalSparseMeetingResidualWitness
