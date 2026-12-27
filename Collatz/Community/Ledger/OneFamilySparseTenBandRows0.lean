import Collatz.Community.Ledger.OneFamilySparseTenBand
namespace CollatzConjecture.OneFamilySparseTenBand
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilySparseDeadCylinder
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000

theorem rows00 : passGroup numericGroup00 = true := by
  unfold numericGroup00
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows01 : passGroup numericGroup01 = true := by
  unfold numericGroup01
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows02 : passGroup numericGroup02 = true := by
  unfold numericGroup02
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows03 : passGroup numericGroup03 = true := by
  unfold numericGroup03
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
end CollatzConjecture.OneFamilySparseTenBand
