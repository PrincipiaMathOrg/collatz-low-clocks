import Collatz.Community.Ledger.OneFamilyWholeIssuerBook

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

set_option maxRecDepth 150000
set_option maxHeartbeats 25000000

theorem rows16 : passGroup numericGroup16=true := by
  unfold numericGroup16
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

#print axioms rows16
end CollatzConjecture.OneFamilyOriginalIssuerSieve
