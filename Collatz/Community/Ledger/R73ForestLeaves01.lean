/- R73 forest leaves chunk 1/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/
import Collatz.Community.Ledger.R73ForestData

namespace R73Forest

set_option maxHeartbeats 8000000 in
def leavesChunk01 : List (Nat × Nat × List Int) := [
    (0, 8, [8, 383, 134, 733, -399, 491, 350, -135]),
    (128, 9, [8, 698, -252]),
    (384, 9, [8, -426, -308, -55]),
    (64, 11, [8, -426, -308, 350, -135]),
    (1088, 11, [12, -138, 13]),
    (576, 11, [90, 418, -35, -513, 336, 248]),
    (1600, 11, [11, 367, -140, -178]),
    (320, 9, [8, 698, -269, 606, -60, -7]),
    (192, 10, [8, -60, -7]),
    (704, 10, [8, 698, 300, -631, -459, -502, 13]),
    (448, 10, [12, 762, 527, -138, 13]),
    (960, 10, [8, -491, 137, -7]),
    (32, 6, [8, 698, -502, -60, -7]),
    (16, 9, [8, 95, 105, -449, 350, -135]),
    (272, 9, [582, -355, 99, -14]),
    (144, 8, [8, -491, -138, 13]),
    (80, 10, [8, 430, -736, -7]),
    (592, 10, [8, -673, -394, -331, 251, 87, -18, 360]),
    (336, 11, [12, -638, -439, 219, 138, -420, 409, -7]),
    (1360, 11, [8, 128, 25, 87, -18, 360])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk01_shape :
    leavesChunk01.length = 20 ∧
    (leavesChunk01.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk01_all :
    (leavesChunk01.all leafCheck) = true := by decide +kernel

theorem leavesChunk01_check :
    ∀ leaf ∈ leavesChunk01, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk01_all leaf hleaf

#print axioms leavesChunk01_check

end R73Forest
