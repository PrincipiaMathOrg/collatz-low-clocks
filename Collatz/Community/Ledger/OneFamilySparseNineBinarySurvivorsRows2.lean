import Collatz.Community.Ledger.OneFamilySparseNineBinarySurvivorsTable
namespace CollatzConjecture.OneFamilySparseNineBinarySurvivors
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilySparseDeadCylinder OneFamilySparseSingleSurvivor
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000
theorem rows08 : passGroup numericGroup08 = true := by
  unfold numericGroup08
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows09 : passGroup numericGroup09 = true := by
  unfold numericGroup09
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows10 : passGroup numericGroup10 = true := by
  unfold numericGroup10
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows11 : passGroup numericGroup11 = true := by
  unfold numericGroup11
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

end CollatzConjecture.OneFamilySparseNineBinarySurvivors
