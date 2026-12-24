import Collatz.Community.Ledger.OneFamilyTwoDyadicBook

namespace CollatzConjecture.OneFamilyTwoDyadicRows
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilyOriginalIssuerSieve OneFamilySparseIssuerLabels
open OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem member13718 : ray13718 ∈ paperRequests :=
  OneFamilyIssuerPayment.member numericGroup13 (numericGroup13[6]'(by decide))
    (List.mem_of_getElem? (i:=13) (show verifiedPackedGroups[13]? = some numericGroup13 from rfl))
    (List.getElem_mem (n:=6) (by decide)) ray13718 20 (by decide +kernel)
theorem member13720 : ray13720 ∈ paperRequests :=
  OneFamilyIssuerPayment.member numericGroup13 (numericGroup13[6]'(by decide))
    (List.mem_of_getElem? (i:=13) (show verifiedPackedGroups[13]? = some numericGroup13 from rfl))
    (List.getElem_mem (n:=6) (by decide)) ray13720 22 (by decide +kernel)

end CollatzConjecture.OneFamilyTwoDyadicRows
