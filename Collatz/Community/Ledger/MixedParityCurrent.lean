import Collatz.Community.Ledger.MixedParityDensity
import Collatz.Community.Ledger.FundedFullFrontier
namespace CollatzConjecture.MixedParityCurrent
open Finset MixedPopulationCount

theorem empty {b : ℕ} (paid : ExactEvenGateCriterion.accepts b=true) :
    FundedFullFrontier.frontier b=∅ := by
  have root : HeightTwoLargeFrontier.root b=true := by
    simp [HeightTwoLargeFrontier.root,HeightTwoLargeFrontier.previous,OriginalZeroFrontier.root,
      MixedCurrentParentUnion.root,TernaryDonorGuard.root,MixedPredecessorGuard.root,paid]
  simp [FundedFullFrontier.frontier,HeightTwoLargeFrontier.frontier,BoundedRepresentativePurchase.guarded,root]

/-- Parents explicitly rejected by the older physical classifier, accepted
by the exact wallet and requiring no callbacks in the newer funded criterion. -/
def current (m r X : ℕ) := (gains m r X).filter fun b=>FundedFullFrontier.frontier b=∅

theorem agree (m r X : ℕ) : current m r X=gains m r X := by
  apply filter_true_of_mem
  intro b mem
  have h : b% m=r ∧ SeparateWalletCriterion.passes b=false ∧ ExactEvenGateCriterion.accepts b=true :=
    (mem_filter.mp mem).2
  exact empty h.2.2

theorem all_four {X m₀ : ℕ} (large : 2^22≤ m₀) (start : 2^(1843+1848*m₀)≤ X) :
    X^5≤2^18455*(24*(current 1152 1108 X).card)^7 := by
  rw [agree];exact MixedParityDensity.all_four large start

theorem all_three {X m₀ : ℕ} (large : 2^22≤ m₀) (start : 2^(779+168*m₀)≤ X) :
    X^5≤2^4735*(24*(current 576 244 X).card)^7 := by
  rw [agree];exact MixedParityDensity.all_three large start

#print axioms empty
#print axioms agree
#print axioms all_four
#print axioms all_three
end CollatzConjecture.MixedParityCurrent
