import Collatz.Community.Ledger.OneFamilyTwoDyadicBook

namespace CollatzConjecture.OneFamilyTwoDyadicRows
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilyOriginalIssuerSieve OneFamilySparseIssuerLabels
open OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem member13713 : ray13713 ∈ paperRequests :=
  OneFamilyIssuerPayment.member numericGroup13 (numericGroup13[6]'(by decide))
    (List.mem_of_getElem? (i:=13) (show verifiedPackedGroups[13]? = some numericGroup13 from rfl))
    (List.getElem_mem (n:=6) (by decide)) ray13713 15 (by decide +kernel)
theorem member13715 : ray13715 ∈ paperRequests :=
  OneFamilyIssuerPayment.member numericGroup13 (numericGroup13[6]'(by decide))
    (List.mem_of_getElem? (i:=13) (show verifiedPackedGroups[13]? = some numericGroup13 from rfl))
    (List.getElem_mem (n:=6) (by decide)) ray13715 17 (by decide +kernel)

end CollatzConjecture.OneFamilyTwoDyadicRows
