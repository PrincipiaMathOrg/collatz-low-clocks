import Collatz.Community.Ledger.OneFamilyWholeIssuerBook

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

set_option maxRecDepth 150000
set_option maxHeartbeats 25000000

theorem rows00 : passGroup numericGroup00=true := by
  unfold numericGroup00
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

#print axioms rows00
end CollatzConjecture.OneFamilyOriginalIssuerSieve
