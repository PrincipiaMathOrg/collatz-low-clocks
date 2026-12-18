import Collatz.Community.Ledger.OriginalSharpTowerPairDescent
import Collatz.Community.Ledger.OriginalSharedTowerHalfRequest
import Collatz.Community.Ledger.OriginalSharedTowerThreeStepPredecessors
import Collatz.Community.Ledger.WidePaidSeparation
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! # One ordinary smaller pair on the sharp family

The original comparison reduces to a single original comparison at arbitrarily
large genuine residual parents. An ordinary path matches each endpoint across
the two pairs. The same family requires a growing delay for directly
affordable upper contacts. The additional request and predecessor classes can
also be removed from both the original targets and later lists of gates.
-/
namespace CollatzConjecture.OriginalSharedTowerSinglePairInduction

open Function
open OriginalSharedTowerInputs (Physical)
open OriginalFourthSharedTowerReduction (lowerStart)
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (upper Q Invariant FromOne Coupled)
open OriginalTwoDonorInterval (Affordable)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open OriginalGateSubstitution (remainingGates)
open private smaller_price from Collatz.Community.Ledger.OriginalSharedTowerRequestCrossing
local notation "T" => shortcutStep
set_option Elab.async false

private theorem estimate : WidePaidDiophantine.CZRational23 :=
  WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23

/-- Both arrows in the meeting equivalence are ordinary Collatz statements.
The single smaller original comparison also suffices for every invariant label. -/
theorem single_pair (L : ℕ) : ∃ B>L,∃ C, S B ∧ Residual4 B ∧ S C ∧ 114*C<B ∧ B<115*C ∧
    Coupled B C ∧ (Meet B (upper B) ↔ Meet C (upper C)) ∧ FromOne B C ∧
    (∀ i ≤ B.log2+1,∀ j ≤ B.log2+1,T^[i] B<T^[j] (upper B)) ∧
    OriginalSharpTowerObservation.Window 155670 B := by
  obtain ⟨B,large,C,w,all,both,equiv,imp,apart⟩:=OriginalSharpTowerPairDescent.cofinal estimate
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds L
  have h:=all 155670 le_rfl
  exact ⟨B,large,C,h.sparse,h.residual,w.sparse,w.scale.1,w.scale.2,both,equiv,imp,apart,h.window⟩

def Removed (B : ℕ) : Prop := OriginalSharpTowerRequestDescent.Removed B ∨
  (Physical B ∧ ∃ u,8192*B+25=3^50*u ∧ (u%81=32 ∨ u%2187=1645 ∨ u%81=34))

theorem solved (B : ℕ) (remove : Removed B) (I : ℕ→Prop) (inv : Invariant I)
    (below : TriplingAgreementBelowWith V I B) : Q I B := by
  rcases remove with previous|⟨ph,u,mass,phase⟩
  · exact OriginalSharpTowerRequestDescent.solved B previous I inv below
  have paths:=OriginalFourthSharedTowerReduction.paired ph.binary (by decide : 8≤50) mass
  have lower : Affordable B B := ⟨lowerStart 50 u,paths.lower_pos,smaller_price mass,62,7,paths.lower⟩
  rcases phase with half|priorBranch|twice
  · obtain ⟨_,_,g⟩:=OriginalSharedTowerHalfRequest.half ph mass half
    exact g.step ph.sparse lower inv below
  · obtain ⟨_,_,g⟩:=OriginalSharedTowerHalfRequest.predecessor ph mass priorBranch
    exact g.step ph.sparse lower inv below
  · obtain ⟨Z,r,fund,hit⟩:=OriginalSharedTowerThreeStepPredecessors.paid_two ph.binary mass twice
    have other : Affordable B (upper B) := ⟨Z,r.pos,fund,72,4,hit⟩
    exact (lower.label ph.sparse inv below).trans (other.label ph.sparse inv below).symm

/-- The exact remaining original induction with the established families deleted. -/
theorem induction_iff : (∀ n, 0<n → ReachesOne n) ↔ ∀ I : ℕ→Prop, Invariant I → ∀ B : ℕ,
    0<B → S B → Residual4 B ∧ ¬Removed B → (∀ C∈remainingGates Removed B,Q I C) → Q I B :=
  TriplingFullHorizonResidual.r4_iff_collatz.trans (OriginalGateSubstitution.reduced_step_iff solved Residual4)

#print axioms single_pair
#print axioms induction_iff
end CollatzConjecture.OriginalSharedTowerSinglePairInduction
