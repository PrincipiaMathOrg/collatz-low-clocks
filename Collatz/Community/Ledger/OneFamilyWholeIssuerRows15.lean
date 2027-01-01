import Collatz.Community.Ledger.OneFamilyWholeIssuerBook

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

set_option maxRecDepth 150000
set_option maxHeartbeats 25000000

theorem rows15 : passGroup numericGroup15=true := by
  unfold numericGroup15
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

#print axioms rows15
end CollatzConjecture.OneFamilyOriginalIssuerSieve
