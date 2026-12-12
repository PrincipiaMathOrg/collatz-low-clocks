import Collatz.Community.Ledger.OriginalGate54Population
namespace CollatzConjecture.OriginalGate54First
open Finset FundedPopulationStrip MixedParityMesh MixedParityEnergy
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4000
def v : ℕ := 0xc0e895e59c28c32798290d7f977b4658e95e22659c47bb9528565c8f0e30c786cbad13f3821392175ec45ede36dfaf12ddcc2faa8ae04dc6c3a491dadc6b0513bc9a00bcef65fb0819319fbf23d4e8bde41f2b871d74d56643b4a4587f98a2a48a50e1f2124b3a537a28dfb7126e73171692038f1e4294fb61bf81efc656da471de4cd84f377a2

private theorem not_mesh {A c : ℕ}
    (test : ∀ i : Fin 120, (score ((i.val+1)*9) (A*v-c)).natAbs≤9) : v∉mesh A c 9 := by
  intro hit
  obtain ⟨j,hj,member⟩:=mem_biUnion.mp hit
  have atj:=test ⟨j,mem_range.mp hj⟩
  change (score ((j+1)*9) (A*v-c)).natAbs≤9 at atj
  have bad:=(mem_filter.mp member).2.2
  omega

private theorem lower_control : ∀ j : Fin 120,
    (score ((j.val+1)*9) (3^(lower 1)*K*v-1)).natAbs≤9 := by decide +kernel
private theorem upper_control : ∀ j : Fin 120,
    (score ((j.val+1)*9) (3^(upper 1)*K*v-10)).natAbs≤9 := by decide +kernel

theorem witness : v∈OriginalGate54Population.narrow 1 := by
  apply mem_sdiff.mpr
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (by decide +kernel),by decide +kernel⟩,?_⟩
  intro bad
  rcases mem_union.mp bad with l|r
  · exact not_mesh lower_control l
  · exact not_mesh upper_control r

theorem exponent : OriginalGate54Population.chosen 1 v=2364 :=
  (OriginalGate54Population.lower_choice (by decide) witness).trans (by decide)
#print axioms witness
#print axioms exponent
end CollatzConjecture.OriginalGate54First
