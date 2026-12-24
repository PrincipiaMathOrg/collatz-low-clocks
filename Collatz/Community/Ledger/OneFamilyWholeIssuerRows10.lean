import Collatz.Community.Ledger.OneFamilyWholeIssuerBook

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

set_option maxRecDepth 150000
set_option maxHeartbeats 25000000

theorem rows10 : passGroup numericGroup10=true := by
  unfold numericGroup10
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

#print axioms rows10
end CollatzConjecture.OneFamilyOriginalIssuerSieve
