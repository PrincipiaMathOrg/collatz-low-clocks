import Collatz.Community.Ledger.SuffixSafeConeChosenRow

/-! Physical survivor checks for original decoded registry chunks 294 through 294. -/
namespace CollatzConjecture.SuffixSafeWallet.ConePhysicalRows
open ConePhysicalScreen
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
private def rows294 : List TriplingOneFamilySparseRequests.RequestRay := [⟨8116398919,7739670528,20754546231466,19791209299968⟩, ⟨10696289095,7739670528,1709475999850,1236950581248⟩, ⟨13276179271,7739670528,543178972174762,316659348799488⟩, ⟨13276179271,7739670528,19914268906,11609505792⟩]
private theorem decode294 : RegistryHistogramComposition.rowsAt 294=rows294 := by decide +kernel
private theorem c294 : chunk 294=true := by
  unfold chunk
  rw [decode294]
  exact ConeChosenRow.all_sound _ (by decide +kernel)
theorem range294 (i : ℕ) (low : 294 ≤ i) (high : i < 295) : chunk i=true := by
  interval_cases i
  · exact c294
end CollatzConjecture.SuffixSafeWallet.ConePhysicalRows
