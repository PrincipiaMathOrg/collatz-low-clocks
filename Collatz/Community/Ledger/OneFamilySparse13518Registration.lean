import Collatz.Community.Ledger.OneFamilySparse13518OwnerCensus
import Collatz.Community.Ledger.OneFamilySparse13518Rails
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparse13518Trit
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparse13518Owner OneFamilySparse13518Rails
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

private def packed := numericGroup13[3]'(by decide)
theorem registered : sibling ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨packed, List.mem_flatten.mpr ⟨numericGroup13, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i:=13) (show verifiedPackedGroups[13]?=some numericGroup13 from rfl)
  · exact List.getElem_mem (n:=3) (by decide : 3<numericGroup13.length)
  · exact List.mem_of_getElem? (i:=13)
      (show (certifiedReader packed.count packed.start packed.bits)[13]?=some sibling by decide +kernel)

#print axioms registered
end CollatzConjecture.OneFamilySparse13518Trit
