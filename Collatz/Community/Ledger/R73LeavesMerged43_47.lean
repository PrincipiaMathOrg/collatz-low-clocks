/- R73 merged leaves. Identical declarations/statements to R73ForestLeaves43.lean, R73ForestLeaves44.lean, R73ForestLeaves45.lean, R73ForestLeaves46.lean, R73ForestLeaves47.lean; merged only to cut poller submissions. No callback discharged by this file alone. -/
import Collatz.Community.Ledger.R73ForestData

namespace R73Forest
/- R73 forest leaves chunk 43/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk43 : List (Nat × Nat × List Int) := [
    (271, 10, [-162, -598, 28, 410, 13]),
    (783, 10, [-162, -598, -258, 72, -207, 668, 13]),
    (143, 9, [8, -473, -225, -731, 341, -491]),
    (399, 9, [8, -473, -225, -411, 542, -663, -341, -474, -716, -37, 356, -60, -7]),
    (79, 9, [-162, -598, -319, -484, -507, 606, 46, 284, -210, 373, -60, -7]),
    (335, 10, [8, -473, 86, 215, 407, 471]),
    (847, 11, [-162, -598, 38, 63]),
    (1871, 15, [108, -214, -291, 310]),
    (18255, 15, [125, 142, 743, -15, 13]),
    (10063, 14, [8, 324, 235]),
    (5967, 13, [-162, -598, -258, -257, 72, -207, 668, 13]),
    (3919, 13, [-162, -598, -271, -562, -23, -46, -303, -420, -7]),
    (8015, 13, [12, -15, 13]),
    (207, 10, [12, -15, 13]),
    (719, 12, [-162, -598, 69, -73]),
    (2767, 12, [-162, -598, -367, -11, -63, -38, 69, -73]),
    (1743, 12, [-162, -598, -139, -706, 481, 13]),
    (3791, 12, [-162, -598, -271, -562, -247, 182, 356, 373, -109]),
    (463, 12, [-162, -598, 275, -299, -610, 284, -210, 373, -109]),
    (2511, 12, [399, 663, -542, 411, 283, -228, -716, -37, -15, 13])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk43_shape :
    leavesChunk43.length = 20 ∧
    (leavesChunk43.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk43_all :
    (leavesChunk43.all leafCheck) = true := by decide +kernel

theorem leavesChunk43_check :
    ∀ leaf ∈ leavesChunk43, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk43_all leaf hleaf

#print axioms leavesChunk43_check


/- R73 forest leaves chunk 44/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk44 : List (Nat × Nat × List Int) := [
    (1487, 12, [-162, -598, -367, -11, 126, -130, 96]),
    (3535, 12, [-162, -598, 509, -112, -15, 13]),
    (975, 10, [8, -189, -132, -341, -474, -716, -37, -15, 13]),
    (47, 9, [-162, -598, -271, -562, 758, 492, -55]),
    (303, 12, [-162, -598, -139, -706, -708, 556, -50, -718, 13]),
    (2351, 12, [-162, -598, -271, -562, 206, 71, 62, 725, 618, 219, 13]),
    (1327, 13, [107, -261, -203, 292, 86, 360]),
    (5423, 13, [108, 360]),
    (3375, 12, [125, 142, 285, 658, -56, -50, -718, 13]),
    (815, 10, [-162, -598, -271, -562, -247, 88, 450, -303, 13]),
    (175, 10, [-162, -598, -271, -562, 758, 492, -55]),
    (687, 10, [-162, -598, 38, 63]),
    (431, 10, [-162, -598, 211, -159, 46, 356, -318, 738, -431, -373, 210, 120, 302, -60, -7]),
    (943, 11, [-162, -598, -271, -562, 758, 492, -55]),
    (1967, 11, [8, 86, 691, -393, -399, -91]),
    (111, 10, [8, -473, 87, 215, -171, 471]),
    (623, 11, []),
    (1647, 12, [8, 215, -171, 471]),
    (3695, 12, [8, -14]),
    (367, 10, [8, 714, 340, 516, 426, -399])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk44_shape :
    leavesChunk44.length = 20 ∧
    (leavesChunk44.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk44_all :
    (leavesChunk44.all leafCheck) = true := by decide +kernel

theorem leavesChunk44_check :
    ∀ leaf ∈ leavesChunk44, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk44_all leaf hleaf

#print axioms leavesChunk44_check


/- R73 forest leaves chunk 45/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk45 : List (Nat × Nat × List Int) := [
    (879, 10, [8, 733, -399]),
    (239, 10, [57, -165, 106, -9]),
    (751, 13, [8, -716, -37, 13]),
    (4847, 13, [-162, -598, 275, -299, 642, 13]),
    (2799, 12, [8, -504, 483, -14]),
    (1775, 11, [-162, -598]),
    (495, 10, [8, 685, -789, 500, -341, 731, 427, -501]),
    (1007, 10, [-162, -598, -271, -562, 538, 430, -736, -210, 373, 431, -738, 318, 385, -7]),
    (31, 9, [-162, -598, 367, 29]),
    (287, 11, [-162, -598, -258, -513, -668, 13]),
    (1311, 12, [-162, -598, 367, -271, -562, -247, 58, -513, -668, 13]),
    (3359, 14, [8, -698, -399, -139, -668, 13]),
    (11551, 14, [12, 50, 13]),
    (7455, 13, [12, 679, -526, 219, 13]),
    (799, 12, [-162, -598, 681, 558, -624, 232, 726, 351, -319, -402, -484, -507, -774, -742, 13]),
    (2847, 12, [-162, -598, 28, -377, 187, 263, 13]),
    (1823, 13, [8, -287, -269, -271, -562, -247, 58, -212, -389, 13]),
    (5919, 13, [8, -698, -399, 9, -67, -322, -7]),
    (3871, 12, [8, -473, -225, 691, 613, 422, -46, 430, -736, 385, -7]),
    (159, 8, [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk45_shape :
    leavesChunk45.length = 20 ∧
    (leavesChunk45.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk45_all :
    (leavesChunk45.all leafCheck) = true := by decide +kernel

theorem leavesChunk45_check :
    ∀ leaf ∈ leavesChunk45, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk45_all leaf hleaf

#print axioms leavesChunk45_check


/- R73 forest leaves chunk 46/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk46 : List (Nat × Nat × List Int) := [
    (95, 9, []),
    (351, 10, [-162, -598, 367, 491, -14]),
    (863, 11, [8, -32, -269, 491, -14]),
    (1887, 11, [125, 142, -15, 13]),
    (223, 10, [12, 679, -618, -665, 219, 13]),
    (735, 10, []),
    (479, 10, [-162, -598, 41, -682, -11]),
    (991, 10, [8, -631, -287, -269, 491, -14]),
    (63, 10, [-162, -598, -367, -682, -11]),
    (575, 10, [8, 522, 313, -399, -271, -562, -46, -415, 561, 430, -736, -302, -210, 373, -60, -7]),
    (319, 11, [8, -777, -411, 691, -393, 13]),
    (1343, 11, [8, -731, 341, -491]),
    (831, 10, [8, -731, 341, -491, -271, -562, 507, 484, 319, -351, -726, 13]),
    (191, 10, [8, 522, 313, -399, -271, -562, 507, 484, 319, 137, 634, 385, -7]),
    (703, 10, []),
    (447, 11, [8, 86, 488, -393, -109]),
    (1471, 11, [8, -491, 478, -84, 178, 140, 661, 625, 788, -766, -90, 39, -10]),
    (959, 11, [8, 86, 691, -393, 736, -430, 356, 288, -60, -7]),
    (1983, 11, []),
    (127, 9, [8, 522, -446, -580, -399])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk46_shape :
    leavesChunk46.length = 20 ∧
    (leavesChunk46.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk46_all :
    (leavesChunk46.all leafCheck) = true := by decide +kernel

theorem leavesChunk46_check :
    ∀ leaf ∈ leavesChunk46, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk46_all leaf hleaf

#print axioms leavesChunk46_check


/- R73 forest leaves chunk 47/47 (13 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk47 : List (Nat × Nat × List Int) := [
    (383, 11, [8, -473, -225, -132, 323, -691, -86, -46, -303, 432, 146, 137, -409, -109]),
    (1407, 11, [12, 679, 526, 161, 13]),
    (895, 11, [8, 522, -446, -580, -399, 321, 72, -344, 274, 137, -409, 385, -7]),
    (1919, 11, [8, -716, -37, 137, -409, 385, -7]),
    (255, 10, [8, 86, 488, 600, -599, 310]),
    (767, 10, [5]),
    (511, 12, [-162, -598, -148, -90]),
    (2559, 12, [8, -458, 70]),
    (1535, 12, [8, 86, -474, -14]),
    (3583, 12, [-162, -598, 275, 405, 726, 351, -146, -432, -105, -95, -109]),
    (1023, 12, [-162, -598, -85, 417, -36, -146, -432, -46, 152, -157]),
    (3071, 12, [8, 302, 467, -760, -356, 152, -157]),
    (2047, 11, [8, 86, 488, 600, -599, 310])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk47_shape :
    leavesChunk47.length = 13 ∧
    (leavesChunk47.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk47_all :
    (leavesChunk47.all leafCheck) = true := by decide +kernel

theorem leavesChunk47_check :
    ∀ leaf ∈ leavesChunk47, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk47_all leaf hleaf

#print axioms leavesChunk47_check


end R73Forest
