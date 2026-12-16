import Collatz.Community.Ledger.OneFamilySparse15280Owner

namespace CollatzConjecture.OneFamilySparse15280
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000

open TriplingPaperOccupancyCensus

theorem rows15 : groupPass numericGroup15 = true := by
  unfold numericGroup15
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows16 : groupPass numericGroup16 = true := by
  unfold numericGroup16
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

end CollatzConjecture.OneFamilySparse15280
