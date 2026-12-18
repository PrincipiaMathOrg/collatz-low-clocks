import Collatz.Community.Ledger.OneFamilySparse12206RawTable
namespace CollatzConjecture.OneFamilySparse12206RawCensus
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000
theorem rows16 : passGroup numericGroup16 = true := by
  unfold numericGroup16
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows17 : passGroup numericGroup17 = true := by
  unfold numericGroup17
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows18 : passGroup numericGroup18 = true := by
  unfold numericGroup18
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

end CollatzConjecture.OneFamilySparse12206RawCensus
