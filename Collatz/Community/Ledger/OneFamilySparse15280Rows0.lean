import Collatz.Community.Ledger.OneFamilySparse15280Owner

namespace CollatzConjecture.OneFamilySparse15280
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000

open TriplingPaperOccupancyCensus

theorem rows00 : groupPass numericGroup00 = true := by
  unfold numericGroup00
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows01 : groupPass numericGroup01 = true := by
  unfold numericGroup01
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows02 : groupPass numericGroup02 = true := by
  unfold numericGroup02
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows03 : groupPass numericGroup03 = true := by
  unfold numericGroup03
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows04 : groupPass numericGroup04 = true := by
  unfold numericGroup04
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

end CollatzConjecture.OneFamilySparse15280
