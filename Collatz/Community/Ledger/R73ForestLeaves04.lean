/- R73 forest leaves chunk 4/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/
import Collatz.Community.Ledger.R73ForestData

namespace R73Forest

set_option maxHeartbeats 8000000 in
def leavesChunk04 : List (Nat × Nat × List Int) := [
    (880, 11, [582, -355, 698, -502, -271, -562, -247, -606, 13]),
    (1904, 11, [582, -355, -716, -37, 13]),
    (240, 12, [8, 54, 448, -14]),
    (2288, 12, [8, -491, 502, 490, -715, 503, 13]),
    (1264, 12, [8, -491, 700, -379, -14]),
    (3312, 13, [8, -491, 278, -727]),
    (7408, 13, [8, -109]),
    (752, 12, [8, -491, 590, -606, 13]),
    (2800, 12, [8, 736, -430, 284, -55]),
    (1776, 11, [8, -491, 700, -379, -14]),
    (496, 12, [8, -55]),
    (2544, 13, [8, -121, -139, -219, -526, -618, -775, 50, 13]),
    (6640, 13, [8, -424, -311, -491, 284, -55]),
    (1520, 12, [8, -424, -311, -491, -139, -138, -219, -526, -618, -775, 50, 13]),
    (3568, 12, [8, 132, 348, -491, 284, -55]),
    (1008, 12, [8, 196, 433, -303, 13]),
    (3056, 14, [8, 132, 348, -491, -315, -505, -83, -525, -14]),
    (11248, 15, [8, -24, 674, 503, 13]),
    (27632, 15, [8, -24, 83, -14]),
    (7152, 13, [8, 13])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk04_shape :
    leavesChunk04.length = 20 ∧
    (leavesChunk04.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk04_all :
    (leavesChunk04.all leafCheck) = true := by decide +kernel

theorem leavesChunk04_check :
    ∀ leaf ∈ leavesChunk04, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk04_all leaf hleaf

#print axioms leavesChunk04_check

end R73Forest
