import Collatz.Community.Ledger.OneFamilyWholeIssuerBook

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

set_option maxRecDepth 150000
set_option maxHeartbeats 25000000

theorem rows13 : passGroup numericGroup13=true := by
  unfold numericGroup13
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

#print axioms rows13
end CollatzConjecture.OneFamilyOriginalIssuerSieve
