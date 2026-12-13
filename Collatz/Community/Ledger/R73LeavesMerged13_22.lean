/- R73 merged leaves. Identical declarations/statements to R73ForestLeaves13.lean, R73ForestLeaves14.lean, R73ForestLeaves15.lean, R73ForestLeaves16.lean, R73ForestLeaves17.lean, R73ForestLeaves18.lean, R73ForestLeaves19.lean, R73ForestLeaves20.lean, R73ForestLeaves21.lean, R73ForestLeaves22.lean; merged only to cut poller submissions. No callback discharged by this file alone. -/
import Collatz.Community.Ledger.R73ForestData

namespace R73Forest
/- R73 forest leaves chunk 13/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk13 : List (Nat × Nat × List Int) := [
    (4866, 13, [8, -473, -371, -216, -222, 734, -14]),
    (2818, 12, [8, 203, -222, 123, -14]),
    (1794, 12, [-162, -598, -417, -271, -562, 206, 363, -60, -7]),
    (3842, 13, [8, 132, 500, -341, -475, 734, -14]),
    (7938, 13, [8, 203, -222, 123, -14]),
    (130, 9, [8, -698, 123, -14]),
    (386, 9, [8, -698, 734, -14]),
    (66, 7, [8, 503, 84, -478, -271, -562, -247, -60, -7]),
    (34, 9, [8, -32, -502, -60, -7]),
    (290, 10, [-162, -598, -258, -257, 72, -344, 274, 211, 485, -484, -507, 178, 140]),
    (802, 10, [8, -339, -215, -491, -60, -7]),
    (162, 8, [-162, -598, -258, -257, 168, 249, 590, -272, -60, -7]),
    (98, 7, [-162, -598, 178, 140]),
    (18, 12, [681, 177, -389, 191, 529, 13]),
    (2066, 12, [8, 698, 332, 123, -14]),
    (1042, 11, [-162, -598, -258, -257, 147, -80, -139, 707, -555, 666, -77, 13]),
    (530, 12, [8, 698, -399, 491, 781, 332, 123, -14]),
    (2578, 14, [-4, 681, 177, 529, 13]),
    (10770, 14, [8, 698, -399, 138]),
    (6674, 15, [-4, 681, 177, -358, -273, -763, -496, 13])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk13_shape :
    leavesChunk13.length = 20 ∧
    (leavesChunk13.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk13_all :
    (leavesChunk13.all leafCheck) = true := by decide +kernel

theorem leavesChunk13_check :
    ∀ leaf ∈ leavesChunk13, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk13_all leaf hleaf

#print axioms leavesChunk13_check


/- R73 forest leaves chunk 14/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk14 : List (Nat × Nat × List Int) := [
    (23058, 15, [8, 64, 699, 138]),
    (14866, 15, [-4, 681, 177, 529, 13]),
    (31250, 15, [8, -32, -132, -332, -604, 123, -14]),
    (1554, 14, [-4, 113, 81]),
    (9746, 14, [8, 87, -473, -167, 543, -728, 444]),
    (5650, 16, [8, -491]),
    (38418, 16, [8, 357, 76, 420, -546, -109]),
    (22034, 15, [8, 83, -524, -14]),
    (13842, 15, [8, -491]),
    (30226, 16, [8, -491, -129]),
    (62994, 16, [8, 672, -34, 278, -727, -129]),
    (3602, 14, [8, -491, -60, -7]),
    (11794, 14, [8, 87, -502, -139, 13]),
    (7698, 14, [-162, -598, -114, -346, -710, 6]),
    (15890, 14, [-4, 45, -675, -546, -109]),
    (274, 9, [8, 698, -399, -60, -385, 495, -455, -7]),
    (146, 11, [8, 698, -399, 562, 271, -139, 13]),
    (1170, 11, [-4, 157, -109]),
    (658, 11, [8, 698, -399, -60, 547, -7]),
    (1682, 11, [108, -491, 403, -570, -62, -353, 211, -280, 402, -46, -606, 178, 140])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk14_shape :
    leavesChunk14.length = 20 ∧
    (leavesChunk14.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk14_all :
    (leavesChunk14.all leafCheck) = true := by decide +kernel

theorem leavesChunk14_check :
    ∀ leaf ∈ leavesChunk14, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk14_all leaf hleaf

#print axioms leavesChunk14_check


/- R73 forest leaves chunk 15/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk15 : List (Nat × Nat × List Int) := [
    (402, 13, [8, 698, -399, -27, -246, -109]),
    (4498, 15, [57, -165, -517, 621, 332, -14]),
    (20882, 16, [108, 447, -686, -14]),
    (53650, 17, [57, -165, 772, -437, 584, -14]),
    (119186, 17, [8, 475, 754, 72, -207, 709, 13]),
    (12690, 17, [8, 99, -734, 123, -14]),
    (78226, 18, [8, 64, 699, -27, -109]),
    (209298, 18, [108, 210, 650, -109]),
    (45458, 16, [108, 736, -430, 591]),
    (29074, 17, [108, 736, -430, 591]),
    (94610, 17, [8, 222, 123, -14]),
    (61842, 16, [108, -569, -547, 464, -7]),
    (2450, 12, [108, -502, -60, 547, -137, -484, -507, 178, 140]),
    (1426, 13, [57, -165, 772, -437, -14]),
    (5522, 14, [57, -165, 772, 686, -447, 123, -14]),
    (13714, 14, [8, 217, -14]),
    (3474, 13, [57, -165, 772, -14]),
    (7570, 13, [8, 698, -399, -27, -246, 95, 105, 650, -98, -484, -507, 178, 140]),
    (914, 10, [8, 698, -399, -60, 547, -7]),
    (82, 10, [8, 87, -731, 341, -138, 745, 207, -72, 15, -56, 13])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk15_shape :
    leavesChunk15.length = 20 ∧
    (leavesChunk15.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk15_all :
    (leavesChunk15.all leafCheck) = true := by decide +kernel

theorem leavesChunk15_check :
    ∀ leaf ∈ leavesChunk15, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk15_all leaf hleaf

#print axioms leavesChunk15_check


/- R73 forest leaves chunk 16/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk16 : List (Nat × Nat × List Int) := [
    (594, 10, [8, -491, -358, -273, -763, 404, -555, 666, -77, 13]),
    (338, 13, [-162, -598, -711, -766, -35]),
    (4434, 13, [-162, -598, 43, -787, -359, -321, 13]),
    (2386, 12, [8, 87, 86, 360, 275, 13]),
    (1362, 11, [8, 87, -399, 507, 484, -60, -385, 495, -455, -7]),
    (850, 10, [-162, -598, -258, -138, 13]),
    (210, 10, [8, -491, 215, 310, 178, 140]),
    (722, 12, [57, -165, 178, 140]),
    (2770, 12, [-162, -598, 452, 367]),
    (1746, 11, [8, -491, 215, 188, 471, 178, 140]),
    (466, 10, [108, 422, 393, -465, -669, -171, 471, 178, 140]),
    (978, 10, [8, 128, 25, -245, -226, 343, -316, 178, 140]),
    (50, 10, [-162, -598, 178, 140, 37, 716, 734, -14]),
    (562, 11, [8, 83, -123, 734, -14]),
    (1586, 11, [-162, -598, 178, 140, 101, -185, -197, 666, -77, 13]),
    (306, 12, [12, -618, 553, -718, 666, -77, 13]),
    (2354, 12, [8, -32, 503, 37, 716, 123, -14]),
    (1330, 11, [12, -638, -618, -718, 666, -77, 13]),
    (818, 10, [-162, -598, 72, -207, 668, -421, -220, 274, -138, 666, -77, 13]),
    (178, 10, [8, -698, -32, -502, 240, -438, 737, -7])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk16_shape :
    leavesChunk16.length = 20 ∧
    (leavesChunk16.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk16_all :
    (leavesChunk16.all leafCheck) = true := by decide +kernel

theorem leavesChunk16_check :
    ∀ leaf ∈ leavesChunk16, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk16_all leaf hleaf

#print axioms leavesChunk16_check


/- R73 forest leaves chunk 17/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk17 : List (Nat × Nat × List Int) := [
    (690, 10, [8, 87, 86, 360, 73, -69, -103]),
    (434, 9, [-162, -598, 178, 140, 37, 716, 734, -14]),
    (114, 7, [-162, -598, 178, 140]),
    (10, 10, [-162, -598]),
    (522, 12, [12, 679, 150, 618, 13]),
    (2570, 12, [8, 567, -647, 64, 699, 95, 105, 413, -109]),
    (1546, 11, [8, 503, 37, 716, 99, -14]),
    (266, 13, [-162, -598, -420, 409, -548, 634, 385, -7]),
    (4362, 13, [-162, -598, -420, -633, 385, -7]),
    (2314, 12, [8, 567, -647, -399, -209, 362, 385, -7]),
    (1290, 11, [-162, -598]),
    (778, 10, [-162, -598, -258, 37, 716, 99, -14]),
    (138, 9, [-162, -598]),
    (394, 12, [8, 87, -203, -65, 782, -414, 385, -7]),
    (2442, 13, [125, 142, -364, 13]),
    (6538, 13, [12, 592, -15, 636, -218, 13]),
    (1418, 11, [8, -300, -502, -209, 362, 385, -7]),
    (906, 11, [8, 87, -203, -65, 13]),
    (1930, 11, [8, 87, -203, -399, 736, -430, -138, 13]),
    (74, 8, [8, 93, 382])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk17_shape :
    leavesChunk17.length = 20 ∧
    (leavesChunk17.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk17_all :
    (leavesChunk17.all leafCheck) = true := by decide +kernel

theorem leavesChunk17_check :
    ∀ leaf ∈ leavesChunk17, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk17_all leaf hleaf

#print axioms leavesChunk17_check


/- R73 forest leaves chunk 18/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk18 : List (Nat × Nat × List Int) := [
    (202, 8, [-162, -598, -258, 37, 716, 99, -14]),
    (42, 11, [12, 13]),
    (1066, 11, [8, -698, 83, -123, 734, -14]),
    (554, 10, [-162, -598, 507, 484, -60, -7]),
    (298, 12, [8, 631, -755, -123, 734, -14]),
    (2346, 12, [8, 459, -733, -399, -139, 13]),
    (1322, 11, [-162, -598, 378, -260]),
    (810, 10, [-162, -598, 37, 716, 83, -123, 734, -14]),
    (170, 11, [8, 93, 382, 507, 484, -402, -590, -271, -562, -420, 634, 385, -7]),
    (1194, 11, [8, 93, 382, 507, 484, -402, 280, -211, 196, -784, -60, -7]),
    (682, 10, [8, 93, 382]),
    (426, 12, [8, 93, 382, 37, 716, -735, 683, 437, 734, -14]),
    (2474, 14, [8, 93, 382, 37, 716, 83, 749, -596, -518, 734, -14]),
    (10666, 14, [-4, 37, 716, -735, -123, 734, -14]),
    (6570, 15, [-162, -598, -44]),
    (22954, 15, [8, 32, 87, -60, -7]),
    (14762, 14, [10, -39, -169, -713, -75]),
    (1450, 11, [8, 93, 382]),
    (938, 12, [8, 32, -83, 99, -14]),
    (2986, 13, [8, 93, 382])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk18_shape :
    leavesChunk18.length = 20 ∧
    (leavesChunk18.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk18_all :
    (leavesChunk18.all leafCheck) = true := by decide +kernel

theorem leavesChunk18_check :
    ∀ leaf ∈ leavesChunk18, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk18_all leaf hleaf

#print axioms leavesChunk18_check


/- R73 forest leaves chunk 19/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk19 : List (Nat × Nat × List Int) := [
    (7082, 13, [12, -529, -358, -786, 528, -708, 13]),
    (1962, 13, [8, 93, 382, 37, 716, 99, -14]),
    (6058, 17, [8, 87, -296, 591]),
    (71594, 18, [8, -32, -462, -83, 477, -14]),
    (202666, 19, [8, -502, -49]),
    (464810, 19, [8, -502, 406, -453, 38, 63, -44]),
    (38826, 18, [157, 634, 385, 547, -7]),
    (169898, 18, [12, -15, 590, -296, 591]),
    (104362, 17, [8, -502, -49]),
    (22442, 15, [8, -32, -462, -290, -145, 734, -14]),
    (14250, 15, [8, 93, -475, -502, -49]),
    (30634, 16, [-162, -598, 406, -453, -199]),
    (63402, 18, [10, -39, -200, -461]),
    (194474, 18, [-162, -598]),
    (128938, 17, [8, -424, -166, -735, 734, -14]),
    (4010, 12, [8, 93, 382]),
    (106, 12, [-4]),
    (2154, 13, [8, 32, -139, -60, -7]),
    (6250, 13, [-162, -598, -258, -271, -562, -60, -7]),
    (1130, 11, [8, 32, -413, -105, -95, 385, -7])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk19_shape :
    leavesChunk19.length = 20 ∧
    (leavesChunk19.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk19_all :
    (leavesChunk19.all leafCheck) = true := by decide +kernel

theorem leavesChunk19_check :
    ∀ leaf ∈ leavesChunk19, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk19_all leaf hleaf

#print axioms leavesChunk19_check


/- R73 forest leaves chunk 20/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk20 : List (Nat × Nat × List Int) := [
    (618, 12, [8, -731, 341, 37, 716, -735, -437, -683, -772, 756, 734, -14]),
    (2666, 12, [8, -731, 341, 37, 716, -735, -437, -683, -54, 756, 734, -14]),
    (1642, 11, [-4]),
    (362, 9, [12, -138, 590, -326, -704, -60, -7]),
    (234, 9, [-162, -598, 37, 716, -735, -772, 756, 734, -14]),
    (490, 12, [8, -502, 491, 772, 735, 123, -14]),
    (2538, 12, [8, 734, -14]),
    (1514, 11, [8, 332, 290, 734, -14]),
    (1002, 10, [8, -733, -252]),
    (26, 11, [8, -733, 325, -581, 226, 245, -695, -753, 500, 13]),
    (1050, 11, [8, -645, -311, 13]),
    (538, 10, [12, -638, 680, 231, 513, -271, -562, 137, 634, 385, 60, 756, 123, -14]),
    (282, 11, [-162, -598, -258, 756, 123, -14]),
    (1306, 11, [8, 132, 578, 694, 13]),
    (794, 10, [12, -638, 680, -668, 207, -72, -271, -562, 137, 634, 385, 60, 13]),
    (154, 12, [8, 132, -473, 577, -394, 457, 341, 178, 140]),
    (2202, 12, [8, 132, 454, 769, -685, -579, 341, 178, 140]),
    (1178, 11, [-162, -598, 178, 140]),
    (666, 11, [12, 512, 688, 761, -479, 13]),
    (1690, 11, [8, 132, 753, 695, -245, -226, 445, 341, 756, 123, -14])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk20_shape :
    leavesChunk20.length = 20 ∧
    (leavesChunk20.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk20_all :
    (leavesChunk20.all leafCheck) = true := by decide +kernel

theorem leavesChunk20_check :
    ∀ leaf ∈ leavesChunk20, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk20_all leaf hleaf

#print axioms leavesChunk20_check


/- R73 forest leaves chunk 21/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk21 : List (Nat × Nat × List Int) := [
    (410, 11, [-162, -598, 178, 140, 756, 123, -14]),
    (1434, 11, [-162, -598, 178, 140]),
    (922, 11, [57, -165, 662, -131, 756, 123, -14]),
    (1946, 12, [8, -424, -311, 172, -109]),
    (3994, 12, [125, 142, -176, -50, -775, 256, 13]),
    (90, 12, [8, 733, -502, 510, 13]),
    (2138, 12, [-248, -336, 513, 590, -272, -138, 13]),
    (1114, 12, [12, 388, 527, -50, 256, -327, -66, -271, -562, 430, -736, -7]),
    (3162, 13, [-162, -598, 606, -374, -196, -138, 13]),
    (7258, 13, [8, -399, 510, 13]),
    (602, 11, [12, -638, 680, 13]),
    (1626, 11, [12, -638, 680, 138, 13]),
    (346, 10, [12, 511, 219, 13]),
    (858, 11, [-162, -598, -258, -257, 37, 716, 83, 123, -14]),
    (1882, 11, [-162, -598]),
    (218, 10, [-162, -598, -140, -178, 168, 249, 37, 716, 123, -14]),
    (730, 11, [28, 410, 482, -139, -706, -375, 138, 13]),
    (1754, 11, [8, 132, -194, -778, 399, 123, -14]),
    (474, 9, [12, -638, 680, 13]),
    (58, 10, [12, 388, -527, -138, -231, -72, -271, -562, -23, -60, -7])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk21_shape :
    leavesChunk21.length = 20 ∧
    (leavesChunk21.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk21_all :
    (leavesChunk21.all leafCheck) = true := by decide +kernel

theorem leavesChunk21_check :
    ∀ leaf ∈ leavesChunk21, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk21_all leaf hleaf

#print axioms leavesChunk21_check


/- R73 forest leaves chunk 22/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk22 : List (Nat × Nat × List Int) := [
    (570, 11, [8, 87, -203, 736, -430, -23, -60, -7]),
    (1594, 11, [8, 123, -14]),
    (314, 9, [-162, -598, 178, 140]),
    (186, 10, [-162, -598, 367, -259, 26, -48, -154, -143, 211, -280, 402, 23, 137, -55]),
    (698, 10, [12, -638, -50, -718, -358, 763, 13]),
    (442, 11, [8, -151, 532, -491, 65, 123, -14]),
    (1466, 11, [8, -151, 532, -491, 431, -181, 210, -60, -7]),
    (954, 10, [57, -165, 118, -42, 178, 140]),
    (122, 9, [-162, -598, 178, 140]),
    (378, 11, [8, 87, -203, -139, 13]),
    (1402, 11, [8, 128, 25, 620, -663, 178, 140]),
    (890, 10, [8, 87, -203, 137, 634, 385, -7]),
    (250, 9, [8, -399, -413, -105, -95, -109]),
    (506, 9, [8, -399, 502, 32, 475, 341, 606, -374, 74, 23, 137, 634, 385, -7]),
    (6, 9, [12, -50, -718, 138, -678]),
    (262, 9, [12, 13]),
    (134, 9, [8, 87, 393, -599, 339, 360]),
    (390, 9, [8, 87, 86, 360]),
    (70, 11, [12, 679, -563, 219, 139, -271, -562, 115, 137, 634, 385, -254, -759, -7]),
    (1094, 11, [8, 86, -339, 599, -691, -366, -263, -410, -28])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk22_shape :
    leavesChunk22.length = 20 ∧
    (leavesChunk22.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk22_all :
    (leavesChunk22.all leafCheck) = true := by decide +kernel

theorem leavesChunk22_check :
    ∀ leaf ∈ leavesChunk22, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk22_all leaf hleaf

#print axioms leavesChunk22_check


end R73Forest
