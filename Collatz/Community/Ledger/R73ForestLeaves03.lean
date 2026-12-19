/- R73 forest leaves chunk 3/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/
import Collatz.Community.Ledger.R73ForestData

namespace R73Forest

set_option maxHeartbeats 8000000 in
def leavesChunk03 : List (Nat × Nat × List Int) := [
    (432, 9, [8, 128, 25, -194, 603, 345, -331, -167, 779, -474, 341, -491, 494, -109]),
    (112, 14, [12, 510, 666, -77, 13]),
    (8304, 14, [8, -333, -686, 123, -14]),
    (4208, 14, [125, 142, 607, -617, -592, 13]),
    (12400, 14, [8, -341, 474, -779, -94, -413, 350, -135]),
    (2160, 13, [582, -355, 155, -65, 294, 16, 100, 350, -135]),
    (6256, 13, [8, -333, 428, 123, -14]),
    (1136, 12, [582, -355, 368, -252]),
    (3184, 12, [8, 128, 25, 368, -252]),
    (624, 12, [582, -355, 368, -252]),
    (2672, 13, [8, 40, 53, 350, -135]),
    (6768, 14, [8, -776, -311, 772, 735, -155, -14]),
    (14960, 14, [17, 727, -278]),
    (1648, 13, [8, -333, -352, 315, 239, -293, 65, -155, -14]),
    (5744, 13, [8, -333, -14]),
    (3696, 13, [12, -526, 219, -366, -328, 139]),
    (7792, 14, [8, -491, 26, -48, 3, 30, -82, -21, -47, -55]),
    (15984, 15, [8, -333, -14]),
    (32368, 15, [8, -491, 239, -293, 65, -155, -14]),
    (368, 10, [8, -491, -271, -562, -60, -7])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk03_shape :
    leavesChunk03.length = 20 ∧
    (leavesChunk03.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk03_all :
    (leavesChunk03.all leafCheck) = true := by decide +kernel

theorem leavesChunk03_check :
    ∀ leaf ∈ leavesChunk03, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk03_all leaf hleaf

#print axioms leavesChunk03_check

end R73Forest
