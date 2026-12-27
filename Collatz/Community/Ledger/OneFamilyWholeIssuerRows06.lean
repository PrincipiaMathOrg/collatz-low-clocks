import Collatz.Community.Ledger.OneFamilyWholeIssuerBook

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

set_option maxRecDepth 150000
set_option maxHeartbeats 25000000

theorem rows06 : passGroup numericGroup06=true := by
  unfold numericGroup06
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

#print axioms rows06
end CollatzConjecture.OneFamilyOriginalIssuerSieve
