import Collatz.Community.Ledger.OneFamilyWholeIssuerBook

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

set_option maxRecDepth 150000
set_option maxHeartbeats 25000000

theorem rows09 : passGroup numericGroup09=true := by
  unfold numericGroup09
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

#print axioms rows09
end CollatzConjecture.OneFamilyOriginalIssuerSieve
