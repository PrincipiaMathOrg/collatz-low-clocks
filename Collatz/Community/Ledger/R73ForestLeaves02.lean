/- R73 forest leaves chunk 2/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/
import Collatz.Community.Ledger.R73ForestData

namespace R73Forest

set_option maxHeartbeats 8000000 in
def leavesChunk02 : List (Nat × Nat × List Int) := [
    (848, 10, [8, 677, -484, -507, -420, 409, -7]),
    (208, 9, [8, -424, -311, -491, -138, 13]),
    (464, 10, [8, 430, -736, -7]),
    (976, 11, [8, 430, -736, -246, 95, 105, 413, 247, 561, -606, 13]),
    (2000, 12, [12, 480, -761, 219, 138, 13]),
    (4048, 12, [582, -355, 83, -14]),
    (48, 11, [-139, 666, -77, 13]),
    (1072, 11, [8, 413, -109]),
    (560, 11, [8, -491, -27, 413, -109]),
    (1584, 12, [12, -638, 219, 13]),
    (3632, 12, [8, -491, 651, -635, 409, -55]),
    (304, 12, [8, -491, 587, -185, -60, -7]),
    (2352, 12, [8, 782, -414, 385, -7]),
    (1328, 11, [8, -60, -7]),
    (816, 10, [8, 413, -109]),
    (176, 11, [582, -355, -32, -502, 491, 350, -135]),
    (1200, 11, [8, -333, -14]),
    (688, 11, [8, 13]),
    (1712, 12, [8, -333, -14]),
    (3760, 12, [8, -420, -717, 438, -240, -60, -7])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk02_shape :
    leavesChunk02.length = 20 ∧
    (leavesChunk02.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk02_all :
    (leavesChunk02.all leafCheck) = true := by decide +kernel

theorem leavesChunk02_check :
    ∀ leaf ∈ leavesChunk02, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk02_all leaf hleaf

#print axioms leavesChunk02_check

end R73Forest
