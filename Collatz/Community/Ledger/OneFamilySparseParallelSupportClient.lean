import Collatz.Community.Ledger.OneFamilySparseParallelSupport
import Collatz.Community.Ledger.OneFamilySparsePositiveClockClient

namespace CollatzConjecture.OneFamilySparseParallelSupportClient

open OneFamilyChainEndToEnd (V)
open OneFamilySparseParallelSupport (lift shifted)
open OneFamilySparsePositiveClock (buyer)
open TriplingMersenneSupport (S paperRequests)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def req0 : TriplingOneFamilySparseRequests.RequestRay := ⟨615,576,154,144⟩

theorem new_guard : S (shifted 0) := by
  have member : req0 ∈ paperRequests :=
    List.mem_of_getElem? (show paperRequests[0]? = some req0 from rfl)
  change TriplingOneFamilySparseRequests.sparse Nat.size paperRequests
    (TriplingOneFamilySparseRequests.parent req0 192996469188775140738466009843271956495809914887821396252) = true
  apply TriplingOneFamilySparseRequests.sparse_of_request member (by decide) (by decide)
  decide +kernel

theorem shifted_original : OneFamilyResidual.StepOn
    (fun n => TriplingFullHorizonResidual.Residual4 n ∧ ∃ j, n = shifted j) := by
  intro P inv n _ _ adr below
  obtain ⟨j,rfl⟩ := adr.2
  have tax : buyer (lift j) ≤ 16396876 * V (shifted j) := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> unfold shifted <;> omega
  obtain ⟨left,right⟩ := OneFamilySparseParallelSupport.shifted_wallet inv _ _ below tax
  exact left.trans right.symm

#print axioms new_guard
#print axioms shifted_original
end CollatzConjecture.OneFamilySparseParallelSupportClient
