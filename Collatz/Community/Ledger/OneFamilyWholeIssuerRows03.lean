import Collatz.Community.Ledger.OneFamilyWholeIssuerBook

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

set_option maxRecDepth 150000
set_option maxHeartbeats 25000000

theorem rows03 : passGroup numericGroup03=true := by
  unfold numericGroup03
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

#print axioms rows03
end CollatzConjecture.OneFamilyOriginalIssuerSieve
