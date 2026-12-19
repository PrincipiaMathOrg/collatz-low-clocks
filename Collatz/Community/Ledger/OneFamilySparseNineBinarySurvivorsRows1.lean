import Collatz.Community.Ledger.OneFamilySparseNineBinarySurvivorsTable
namespace CollatzConjecture.OneFamilySparseNineBinarySurvivors
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilySparseDeadCylinder OneFamilySparseSingleSurvivor
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000
theorem rows04 : passGroup numericGroup04 = true := by
  unfold numericGroup04
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows05 : passGroup numericGroup05 = true := by
  unfold numericGroup05
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows06 : passGroup numericGroup06 = true := by
  unfold numericGroup06
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

theorem rows07 : passGroup numericGroup07 = true := by
  unfold numericGroup07
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

end CollatzConjecture.OneFamilySparseNineBinarySurvivors
