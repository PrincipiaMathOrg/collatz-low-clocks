import Collatz.Community.Ledger.RayExitNegativeLift

/-! Exact phases of the two gap-six examples in the original ray. -/
namespace CollatzConjecture.RayGapPhases
open RayExitNegativeLift
open private mkPhase from Collatz.Community.Ledger.RayExitNegativeLift
set_option maxHeartbeats 1000000

theorem phase8 (i : ℕ) : Phase 8 (3331871442361+2^42*i) := by
  apply mkPhase _ (1378445664668523315455+1819538433915500888064*i)
    (5384553377611419201+7107572007482425344*i)
  all_goals first | omega | (unfold x; omega)

theorem phase11 (i : ℕ) : Phase 11 (560860505283524396025273+2^79*i) := by
  apply mkPhase _ (232036483209558466780478631733247+250075458159428273334202776158208*i)
    (113299064067167220107655581901+122107157304408336588966199296*i)
  all_goals first | omega | (unfold x; omega)

#print axioms phase8
#print axioms phase11
end CollatzConjecture.RayGapPhases
