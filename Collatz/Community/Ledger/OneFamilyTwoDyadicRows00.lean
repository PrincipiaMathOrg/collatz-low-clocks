import Collatz.Community.Ledger.OneFamilyTwoDyadicBook

namespace CollatzConjecture.OneFamilyTwoDyadicRows
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilyOriginalIssuerSieve OneFamilySparseIssuerLabels
open OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

set_option maxHeartbeats 25000000
theorem group00 : groupOK numericGroup00=true := by
  unfold numericGroup00
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
#print axioms group00

end CollatzConjecture.OneFamilyTwoDyadicRows
