import Collatz.Community.Ledger.OneFamilyWholeIssuerBook

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

set_option maxRecDepth 150000
set_option maxHeartbeats 25000000

theorem rows18 : passGroup numericGroup18=true := by
  unfold numericGroup18
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

#print axioms rows18
end CollatzConjecture.OneFamilyOriginalIssuerSieve
