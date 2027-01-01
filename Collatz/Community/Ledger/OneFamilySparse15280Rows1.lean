import Collatz.Community.Ledger.OneFamilySparse15280Owner

namespace CollatzConjecture.OneFamilySparse15280
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000

open TriplingPaperOccupancyCensus

theorem rows05 : groupPass numericGroup05 = true := by
  unfold numericGroup05
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows06 : groupPass numericGroup06 = true := by
  unfold numericGroup06
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows07 : groupPass numericGroup07 = true := by
  unfold numericGroup07
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows08 : groupPass numericGroup08 = true := by
  unfold numericGroup08
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows09 : groupPass numericGroup09 = true := by
  unfold numericGroup09
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

end CollatzConjecture.OneFamilySparse15280
