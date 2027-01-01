import Collatz.Community.Ledger.OneFamilySparseCharacterConnector
import Collatz.Community.Ledger.OneFamilySparseAffordableWindow

namespace CollatzConjecture.OneFamilySparseCharacterConnectorGuard
open OneFamilySparseCharacterConnector (buyer)
open OneFamilyResidual (StepOn)
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private def req0 : TriplingOneFamilySparseRequests.RequestRay := ⟨615,576,154,144⟩
theorem sample_support : S (buyer 596474065321396) := by
  have mem : req0 ∈ paperRequests :=
    List.mem_of_getElem? (show paperRequests[0]? = some req0 from rfl)
  change TriplingOneFamilySparseRequests.sparse Nat.size paperRequests
    (TriplingOneFamilySparseRequests.parent req0 46854035202908878128687354443411189464936531282581429904404) = true
  apply TriplingOneFamilySparseRequests.sparse_of_request mem (by decide) (by decide)
  decide +kernel

#print axioms sample_support
end CollatzConjecture.OneFamilySparseCharacterConnectorGuard
