import Collatz.Community.Ledger.OneFamilySparse13518OwnerTable
namespace CollatzConjecture.OneFamilySparse13518Owner
open TriplingPaperOccupancyCensus
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000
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
theorem rows08 : passGroup numericGroup08 = true := by
  unfold numericGroup08
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows09 : passGroup numericGroup09 = true := by
  unfold numericGroup09
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
end CollatzConjecture.OneFamilySparse13518Owner
