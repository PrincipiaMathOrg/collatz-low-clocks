import Collatz.Community.Ledger.OneFamilySparseCharacterBank
import Collatz.Community.Ledger.OneFamilySparseCharacterForward
import Collatz.Community.Ledger.OneFamilySparseCharacterAncestor
import Collatz.Community.Ledger.OneFamilySparseCharacterWindowUnion
import Collatz.Community.Ledger.OneFamilySparseCharacterConnectorGuard
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow0
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow1
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow2
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow3
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow4
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow5

namespace CollatzConjecture.OneFamilySparseCharacterResidual
open OneFamilySparseCharacterWindow OneFamilySparseCharacterWindow0 OneFamilySparseCharacterWindow1 OneFamilySparseCharacterWindow2 OneFamilySparseCharacterWindow3 OneFamilySparseCharacterWindow4 OneFamilySparseCharacterWindow5 OneFamilySparseCharacterConnectorGuard
open OneFamilySparseCharacterConnector (buyer)
open OneFamilyResidual (StepOn)
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
private theorem from_tests {b H : ℕ}
    (addr : 10+144*(b/144)=b) (full : b.log2+1=H) (short : TriplingSymmetricResidual.clock b=H)
    (fwd : ResistantTwoBlockNative.forwardCheck b (9*b-1)=false)
    (bank : TriplingExactWordDecision.bank b (6*b-1)=false)
    (no : TriplingShortAncestorResidual.search b H (9*b-1)=false) : Residual4 b := by
  have other : TriplingShortAncestorResidual.shortAncestor b (9*b-1)=false := by
    rw [←TriplingShortAncestorResidual.reverse_search_eq,full,no]
  unfold Residual4 TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
  simp only [addr,full,short,no,fwd,bank,other,Bool.or_false,Bool.and_false]

theorem sample_residual : Residual4 (buyer 596474065321396) := by
  change Residual4 B
  exact from_tests (H:=203) (by decide) (by decide) (by decide)
    OneFamilySparseCharacterForward.miss OneFamilySparseCharacterBank.miss
    OneFamilySparseCharacterAncestor.no_ancestor

theorem concrete (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (buyer 596474065321396)) :
    S (buyer 596474065321396) ∧ Residual4 (buyer 596474065321396) ∧ (P (buyer 596474065321396) ↔ P (9*buyer 596474065321396-1)) := by
  exact ⟨sample_support,sample_residual,(OneFamilySparseCharacterConnector.self_wallet inv _ below).2⟩

#print axioms concrete
#print axioms sample_support
#print axioms sample_residual
end CollatzConjecture.OneFamilySparseCharacterResidual
