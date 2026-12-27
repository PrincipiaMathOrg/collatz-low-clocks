import Collatz.Community.Ledger.OneFamilySparseQ2TwoEnded

namespace CollatzConjecture.OneFamilySparseQ2Guard
open OneFamilySparseQ2TwoEnded

open TriplingMersenneSupport (paperRequests chunks)
open TriplingOneFamilySparseRequests (RequestRay parent sparse sparse_of_request)

def originalRay : RequestRay := ⟨25435,13824,271306,147456⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem original_ray_mem : originalRay ∈ paperRequests := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  let c := chunks[0]'(by decide +kernel)
  have first : c ∈ chunks := List.getElem_mem (by decide +kernel : 0 < chunks.length)
  refine ⟨c, first, ?_⟩
  apply List.mem_of_getElem? (i := 0)
  dsimp only [c]
  decide +kernel


theorem original_coordinates (j : ℕ) :
    buyer j = parent originalRay (90508020123502682+150094635296999121*j) := by
  change 13345950615331211748298 + 22132354542354302386176*j =
    271306 + 147456*(90508020123502682+150094635296999121*j)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The named 90-bit buyer comes from the original request and misses both scans. -/
theorem genuine_control :
    TriplingMersenneSupport.S (buyer 49000) ∧
    OneFamilySparseForwardWindow.scan (buyer 49000) 0 124 (buyer 49000) = false ∧
    OneFamilySparseForwardWindow.scan (buyer 49000) 0 124 (9*buyer 49000-1) = false ∧
    OneFamilySparseForwardWindow.clock (Nat.log2 (buyer 49000)) = 124 := by
  constructor
  · change sparse Nat.size paperRequests (parent originalRay 7354727637573080431682) = true
    apply sparse_of_request original_ray_mem (by decide)
    · decide +kernel
    · decide +kernel
  · decide +kernel

end CollatzConjecture.OneFamilySparseQ2Guard
