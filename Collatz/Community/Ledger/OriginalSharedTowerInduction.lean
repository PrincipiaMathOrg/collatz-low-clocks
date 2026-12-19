import Collatz.Community.Ledger.OriginalSharedTowerPriceBoundary
import Collatz.Community.Ledger.OriginalSharedTowerGateRemoval
import Collatz.Community.Ledger.WidePaidSeparation
import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! # The two common-tower prices at the published project ranks

These statements instantiate the cofinality estimate, the sparse request
rule and the size bound with the established paper theorems.
-/
namespace CollatzConjecture.OriginalSharedTowerInduction

open Function
open OriginalSharedTowerGateRemoval (Remaining Removed)
open OriginalSharedTowerPriceBoundary (Fifty)
open OriginalFourthSharedTowerReduction (lowerStart upperStart)
open OriginalSinglePairReduction (upper Q Invariant)
open OriginalSharedTowerRankStep (price)
open OriginalGateSubstitution (remainingGates)
open TriplingMersenneSupport (S)
local notation "T" => shortcutStep
set_option Elab.async false

private theorem estimate : WidePaidDiophantine.CZRational23 :=
  WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23

/-- The recursion retains only the cheaper earlier gates outside the removed class. -/
theorem induction_iff : (∀ n,0<n → ReachesOne n) ↔ ∀ I : ℕ→Prop, Invariant I → ∀ B : ℕ,
    0<B → S B → Remaining B → (∀ C∈remainingGates Removed B,Q I C) → Q I B :=
  TriplingFullHorizonResidual.r4_iff_collatz.trans OriginalSharedTowerGateRemoval.gates_iff

theorem source_step {m B u : ℕ} (node : Fifty m B u) {I : ℕ→Prop} (inv : Invariant I)
    (below : TriplingAgreementBelowWith price I B) : Q I B :=
  node.source_step OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds inv below

theorem boundary (L J : ℕ) :
    (∃ B>L,OriginalDyadicPaidResidual.Paid B) ∧
    ∃ B>L, ∃ m u, Fifty m B u ∧ 196609*lowerStart 50 u≤B ∧ B<196609*upperStart 50 u ∧
      (∀ {y j s : ℕ}, s≤4 → 0<y → 196609*y≤B → T^[j] y=T^[s] (upper B) → J<shortcutOddCount j y) :=
  OriginalSharedTowerPriceBoundary.boundary estimate L J

#print axioms induction_iff
#print axioms source_step
#print axioms boundary
end CollatzConjecture.OriginalSharedTowerInduction
