import Collatz.Community.Ledger.MixedGuardedParentPurchase
import Collatz.Community.Ledger.AdjacentReversePurchase
import Collatz.Community.Ledger.TernaryDonorGuard
namespace CollatzConjecture.MixedCurrentParentUnion
open Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q Refines Menu)

def callbacks := AdjacentReversePurchase.menu (MersenneNamedReceipt.menu SingleBottomPrice.frontier)

theorem receipts : Refines ScaledResidualRecursion.frontier callbacks :=
  IndependentParentFrontier.trans
    (IndependentParentFrontier.trans IndependentTypedFrontier.receipts (MersenneNamedReceipt.receipts _))
    (AdjacentReversePurchase.receipts _)

def root (b : ℕ) := (TernaryDonorGuard.root b || OriginalPaidCallers.bought b) || MixedAllElevenPurchase.covered b

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ} (bot : Bottom b)
    (below : TriplingAgreementBelowWith W P b) (hit : root b=true) : Q P b := by
  change ((TernaryDonorGuard.root b || OriginalPaidCallers.bought b) || MixedAllElevenPurchase.covered b)=true at hit
  rcases Bool.or_eq_true_iff.mp hit with old|last
  · rcases Bool.or_eq_true_iff.mp old with prev|original
    · rcases Bool.or_eq_true_iff.mp prev with earlier|six
      · rcases Bool.or_eq_true_iff.mp earlier with exactHit|inverseHit
        · exact ExactEvenGateCriterion.paid inv bot below exactHit
        exact CommonPredecessorWallet.sound inv bot below inverseHit
      exact TernaryDonorGuard.pay inv below six
    rcases OriginalPaidCallers.recognize original with ⟨u,rfl⟩|⟨u,rfl⟩
    · exact ActualMixedParentClosure.closes inv u below
    exact MixedAlternativePurchase.closes inv u below
  exact MixedAllElevenPurchase.pay inv last below

def frontier := BoundedRepresentativePurchase.guarded root callbacks ReverseTypedFrontier.size

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) :=
  BoundedRepresentativePurchase.criterion receipts (fun b _=>ReverseTypedFrontier.short b)
    ReverseTypedFrontier.supports inv root (fun _ bot below ok=>pay inv bot below ok)

/-- Direct purchases at the original parent remain valid under any shorter
future support bound and any further funded pointwise refinements. -/
theorem extend {F : Menu} {size : ℕ→ℕ} (rest : Refines callbacks F)
    (short : ∀ b,Bottom b → size b≤IndependentParentEndpoints.cap b)
    (support : ∀ b,Bottom b → BoundedRepresentativePurchase.Supports b (size b))
    {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (fresh : ℕ→Bool)
    (extra : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → fresh b=true → Q P b) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d∈BoundedRepresentativePurchase.guarded (fun n=>root n || fresh n) F size b,Q P d) := by
  apply BoundedRepresentativePurchase.criterion (IndependentParentFrontier.trans receipts rest) short support inv
  intro b bot below yes
  rcases Bool.or_eq_true_iff.mp yes with old|added
  · exact pay inv bot below old
  exact extra b bot below added

#print axioms pay
#print axioms criterion
#print axioms extend
end CollatzConjecture.MixedCurrentParentUnion
