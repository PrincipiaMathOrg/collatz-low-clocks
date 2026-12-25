import Collatz.Community.Ledger.OneFamilyWholeIssuerBook

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

set_option maxRecDepth 150000
set_option maxHeartbeats 25000000

theorem rows08 : passGroup numericGroup08=true := by
  unfold numericGroup08
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

#print axioms rows08
end CollatzConjecture.OneFamilyOriginalIssuerSieve
