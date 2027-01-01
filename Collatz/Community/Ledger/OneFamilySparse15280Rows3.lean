import Collatz.Community.Ledger.OneFamilySparse15280Rows3A

namespace CollatzConjecture.OneFamilySparse15280
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000

open TriplingPaperOccupancyCensus

theorem rows17 : groupPass numericGroup17 = true := by
  unfold numericGroup17
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows18 : groupPass numericGroup18 = true := by
  unfold numericGroup18
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

end CollatzConjecture.OneFamilySparse15280
