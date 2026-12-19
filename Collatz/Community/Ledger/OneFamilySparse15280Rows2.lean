import Collatz.Community.Ledger.OneFamilySparse15280Rows2A
import Collatz.Community.Ledger.OneFamilySparse15280Rows2B

namespace CollatzConjecture.OneFamilySparse15280
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000

open TriplingPaperOccupancyCensus

theorem rows14 : groupPass numericGroup14 = true := by
  unfold numericGroup14
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

end CollatzConjecture.OneFamilySparse15280
