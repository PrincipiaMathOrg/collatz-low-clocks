/- R73 merged leaves. Identical declarations/statements to R73ForestLeaves33.lean, R73ForestLeaves34.lean, R73ForestLeaves35.lean, R73ForestLeaves36.lean, R73ForestLeaves37.lean, R73ForestLeaves38.lean, R73ForestLeaves39.lean, R73ForestLeaves40.lean, R73ForestLeaves41.lean, R73ForestLeaves42.lean; merged only to cut poller submissions. No callback discharged by this file alone. -/
import Collatz.Community.Ledger.R73ForestData

namespace R73Forest
/- R73 forest leaves chunk 33/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk33 : List (Nat × Nat × List Int) := [
    (2077, 12, [126, -130, 96]),
    (1053, 11, [8, -777, 216, 601, 424]),
    (541, 13, [-169, -643]),
    (4637, 14, []),
    (12829, 14, [-162, -598, 139, 297, -530]),
    (2589, 12, [8, -502, 302, -60, 409, -7]),
    (1565, 11, [8, -476, 282, -696, 313, -399, 302, -60, 409, -7]),
    (285, 11, [92, -79, -117, 170, 90, 748, 625, 102, 198, -611, -139, -513, 336, 248]),
    (1309, 11, [8, 325, -581, -399, 491, -155, 734, -14]),
    (797, 10, [8, -502, 206, -121, -139, -513, 336, 248]),
    (157, 11, [12, -527, 785, -15, 121, -206, 71, -138, 13]),
    (1181, 11, [8, -698, -399, -138, 13]),
    (669, 10, [73, -69, -103, 15, -785, -138, 13]),
    (413, 10, [12, -638, 785, -15, 121, -206, -124, -420, 634, 385, -109]),
    (925, 12, [8, 395, -474, -445, -399, 302, -60, -7]),
    (2973, 12, [73, -69, -103, -85, 417, 302, -60, -7]),
    (1949, 12, []),
    (3997, 12, [12, -638, -138, 13]),
    (93, 11, [8, -777, -193, -491, 399, -14]),
    (1117, 11, [126, -130, 96, 391, 213, 73, -69, -103, 38, 63])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk33_shape :
    leavesChunk33.length = 20 ∧
    (leavesChunk33.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk33_all :
    (leavesChunk33.all leafCheck) = true := by decide +kernel

theorem leavesChunk33_check :
    ∀ leaf ∈ leavesChunk33, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk33_all leaf hleaf

#print axioms leavesChunk33_check


/- R73 forest leaves chunk 34/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk34 : List (Nat × Nat × List Int) := [
    (605, 10, [8, 32, -399, 302, -60, -55]),
    (349, 9, [8, -698, -399, 302, 240, -438, 409, -7]),
    (221, 11, [8, -473, -457, -729, -768, 87, 292, 413, 585, 350, -135]),
    (1245, 11, [57, -165]),
    (733, 11, [8, 32, 361, 123, -14]),
    (1757, 11, [12, -638, 161, 13]),
    (477, 11, [73, -69, -103, -367, 611, 6]),
    (1501, 12, [73, -69, -103, -367, 41, -682, -11, -49]),
    (3549, 12, [12, -638, -527, -615, -334, -138, 13]),
    (989, 10, [8, -399, 491, -155, -448, 123, -14]),
    (61, 8, [8, -502, 491, -155, 123, -14]),
    (189, 11, [57, -165, 66, 335, 13]),
    (1213, 11, [8, 734, -14]),
    (701, 11, [8, -716, -37, 302, 240, 409, -7]),
    (1725, 11, [57, -165, -484, -507, 13]),
    (445, 9, [8, -733, 325, -581, -399, 491, -155, 734, -14]),
    (125, 12, [57, -165, -711, -767, -139, -275]),
    (2173, 12, [12, 597, -774, -742, 13]),
    (1149, 12, [8, 270, 139, -271, -562, -247, 137, -55]),
    (3197, 12, [57, -165, 469, -571, 88, 124, 415, 159, -536, -211, 597, -774, -742, 13])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk34_shape :
    leavesChunk34.length = 20 ∧
    (leavesChunk34.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk34_all :
    (leavesChunk34.all leafCheck) = true := by decide +kernel

theorem leavesChunk34_check :
    ∀ leaf ∈ leavesChunk34, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk34_all leaf hleaf

#print axioms leavesChunk34_check


/- R73 forest leaves chunk 35/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk35 : List (Nat × Nat × List Int) := [
    (637, 12, [8, -579, 325, -581, -399, 491, -413, -55]),
    (2685, 12, [8, -579, 560, 313, -399, 386, -676, -317, -7]),
    (1661, 11, [12, -657, -742, 13]),
    (381, 9, [8, -733, 325, -581, -399, -484, -507, 597, -774, -742, 13]),
    (253, 11, [8, -579, 236, 313, -399, 88, 175, 357, 430, -736, 687, 463, -7]),
    (1277, 12, [8, -579, 236, 313, 596, 621, 734, -14]),
    (3325, 12, [8, -317, 736, -430, 782, 701, -7]),
    (765, 10, [8, -491, 88, 124, 432, 146, 597, -774, -742, 13]),
    (509, 12, [8, -777, 251, 224, 18, -139, 13]),
    (2557, 12, [12, 116, 387, 13]),
    (1533, 12, [8, -579, 696, 236, 313, -604, 123, -14]),
    (3581, 12, [8, -621, -596, -604, 123, -14]),
    (1021, 10, [8, -777, -566, -225, -132, -491, -484, -507, -657, -742, 13]),
    (3, 7, [-162, -598, 37, 716, 83, -14]),
    (67, 7, [-162, -598, -271, -562, -247, 430, -736, 385, -7]),
    (35, 6, [-162, -598, -139, 211, 536, -402, 430, -736, -7]),
    (19, 10, [8, -340, -714, -579, -474, -459, -698, 86, 360]),
    (531, 11, [8, -777, 542, -663, -348, -578, 426, 430, -736, 385, -7]),
    (1555, 11, [-162, -598, -139, -557, -641, 482, 491, -348, -578, 426, 430, -736, 385, -7]),
    (275, 12, [8, -179, 542, -663, -341, 731, 86, 360])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk35_shape :
    leavesChunk35.length = 20 ∧
    (leavesChunk35.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk35_all :
    (leavesChunk35.all leafCheck) = true := by decide +kernel

theorem leavesChunk35_check :
    ∀ leaf ∈ leavesChunk35, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk35_all leaf hleaf

#print axioms leavesChunk35_check


/- R73 forest leaves chunk 36/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk36 : List (Nat × Nat × List Int) := [
    (2323, 12, [8, 324, 87, 215, 370, 599, 122, 456, -330, -628, 430, -736, 385, -7]),
    (1299, 11, [-162, -598, -271, -562, 772, 155, -716, -37, 491, -341, 731, 86, 360]),
    (787, 10, [-162, -598, -271, -562, 606, 158, -535, -739, -433, -196, 491, -341, 731, 86, 360]),
    (147, 8, [-162, -598]),
    (83, 11, [-162, -598]),
    (1107, 11, [8, -777, 542, -663, -491, 37, 716, 83, -14]),
    (595, 12, [90, -35, 29]),
    (2643, 13, [-279, -192, -441, -109]),
    (6739, 13, [-162, -598]),
    (1619, 11, [-162, -598, -271, -562, 112, -509, 37, 716, 83, -14]),
    (339, 10, [-162, -598, -271, -562, -46, -606, 430, -736, 385, -7]),
    (851, 10, [-162, -598]),
    (211, 9, [-162, -598, -271, -562, -46, -606, 430, -736, 385, -7]),
    (467, 9, [-162, -598]),
    (51, 9, [-162, -598, -271, -562, -247, -23, -536, -211, 37, 716, 83, -14]),
    (307, 9, [-162, -598, 502, 86, 360]),
    (179, 9, []),
    (435, 9, [-162, -598, -139, 15, 13]),
    (115, 12, [12, 680, 13]),
    (2163, 12, [8, 454, -340, -714, -195, 474, -475, -32, -502, 491, 86, 360])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk36_shape :
    leavesChunk36.length = 20 ∧
    (leavesChunk36.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk36_all :
    (leavesChunk36.all leafCheck) = true := by decide +kernel

theorem leavesChunk36_check :
    ∀ leaf ∈ leavesChunk36, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk36_all leaf hleaf

#print axioms leavesChunk36_check


/- R73 forest leaves chunk 37/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk37 : List (Nat × Nat × List Int) := [
    (1139, 12, [-162, -598, -271, -562, 86, 360]),
    (3187, 13, [8, 454, 516, 521, -205, 426, 678, -364, 13]),
    (7283, 13, [-162, -598, 590, -272, 19, 29]),
    (627, 10, [-162, -598, 681, -351, -726, 678, -364, 13]),
    (371, 11, [8, 542, -663, -491, 211, -402, 23, -209, 362, 385, -7]),
    (1395, 11, [-162, -598, 37, 716, -155, -14]),
    (883, 12, [8, -579, -399, 491, -136, -109]),
    (2931, 12, [8, -225, -399, -310, 599, -600, -465, -323, -702, -55]),
    (1907, 11, []),
    (243, 10, [-162, -598, 681, -351, -726, 15, -138, 13]),
    (755, 10, [-162, -598, 681, -351, -726, 678, -364, 13]),
    (499, 10, [-162, -598]),
    (1011, 12, [8, -179, -646, 225, -399, 491, 86, 360]),
    (3059, 12, [8, -473, 412, 542, -663, 86, 360]),
    (2035, 12, [-162, -598, -139, -706, 666, -77, -138, 13]),
    (4083, 12, [-271, -562, 538, -272, 399, -583, -252]),
    (11, 10, [10, -39]),
    (523, 10, [8, -698, -399, 491, -14]),
    (267, 9, [8, 337, -568, -94, -502, 491, -14]),
    (139, 9, [8, -579, -731, 341, 756, -14])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk37_shape :
    leavesChunk37.length = 20 ∧
    (leavesChunk37.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk37_all :
    (leavesChunk37.all leafCheck) = true := by decide +kernel

theorem leavesChunk37_check :
    ∀ leaf ∈ leavesChunk37, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk37_all leaf hleaf

#print axioms leavesChunk37_check


/- R73 forest leaves chunk 38/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk38 : List (Nat × Nat × List Int) := [
    (395, 9, [10, -39]),
    (75, 7, [8, -579, -474, -731, 341, -382, 119, -32, 459, -399, 37, 716, 83, -14]),
    (43, 9, [8, -194, -243, 444]),
    (299, 11, [8, -119, 382, 152, -157]),
    (1323, 12, [8, 771, -399, 491, -14]),
    (3371, 12, [8, -732, -630, -697, 282, 503, 491, -14]),
    (811, 12, [8, -579, -731, 341, 491, -14]),
    (2859, 12, [8, -32, 503, 533, -7]),
    (1835, 12, [8, 94, 568, -337, 398, -475, -32, 503, 303, 46, -109]),
    (3883, 12, [-523, -355, -32, 503, 37, 716, 83, -14]),
    (171, 10, [-271, -562, -588, -196, 491, -14]),
    (683, 10, [8, -194, -243, 444]),
    (427, 11, [8, 698, 419, 282, 337, -568, -94, -399, 37, 716, 83, -14]),
    (1451, 11, [8, -194, -243, 444]),
    (939, 10, [8, 475, 754, -341, 731, -502, 37, 716, 83, -14]),
    (107, 8, [-271, -562, 533, 736, -430, 137, -7]),
    (235, 9, [8, -474, -731, -475, 83, -14]),
    (491, 9, [8, 503, 37, 716, 83, -14]),
    (27, 11, [-162, -598, 29]),
    (1051, 12, [-162, -598, 491, 174, 270, -209, 362, 385, -7])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk38_shape :
    leavesChunk38.length = 20 ∧
    (leavesChunk38.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk38_all :
    (leavesChunk38.all leafCheck) = true := by decide +kernel

theorem leavesChunk38_check :
    ∀ leaf ∈ leavesChunk38, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk38_all leaf hleaf

#print axioms leavesChunk38_check


/- R73 forest leaves chunk 39/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk39 : List (Nat × Nat × List Int) := [
    (3099, 12, [-162, -598, 303, -508, -46, -606, -210, 373, -288, -229, 623, -605, -60, -7]),
    (539, 12, [8, -354, -193, 160, 536, -67, -322, 438, -240, -60, -7]),
    (2587, 12, [12, -638, 761, -138, 13]),
    (1563, 11, [8, -473, 457, -167, -491, 509, 152, -157]),
    (283, 10, [12, -638, 761, -512, 680, 13]),
    (795, 12, [8, -194, -225, -491, 211, 536, 152, -157]),
    (2843, 12, [-271, -562, 736, -430, 152, -157]),
    (1819, 12, [-162, -598, 509, 152, -157]),
    (3867, 12, [-162, -598, -258, -451, 289, 509, 152, -157]),
    (155, 10, [-162, -598, 275, 519, -610, 509, 152, -157]),
    (667, 10, [-162, -598, -248, -336, 513, 509, 152, -157]),
    (411, 12, [8, -473, 457, -167, -491, 303, -606, -138, 13]),
    (2459, 12, [-91, 200]),
    (1435, 11, [628, 330, -456, 600, -599, 310, 37, 716, 24, 356, -60, -7]),
    (923, 11, [8, -399, 37, 716, 24, 120, -356, -702, -7]),
    (1947, 11, [8, -194, -225, -491, 196, 433, 739, 535, -158, -606, 84, -478]),
    (91, 10, [-162, -598, 275, -619, -351, -726, 399, 384, -770, -14]),
    (603, 12, [8, -194, -225, 120, -60, -7]),
    (2651, 12, [125, 164, -138, 13]),
    (1627, 11, [-162, -598, 530, -297, 509, 120, -60, -7])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk39_shape :
    leavesChunk39.length = 20 ∧
    (leavesChunk39.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk39_all :
    (leavesChunk39.all leafCheck) = true := by decide +kernel

theorem leavesChunk39_check :
    ∀ leaf ∈ leavesChunk39, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk39_all leaf hleaf

#print axioms leavesChunk39_check


/- R73 forest leaves chunk 40/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk40 : List (Nat × Nat × List Int) := [
    (347, 9, [-162, -598, 275, -619, -351, -726, 211, 173, -402, 356, -60, -7]),
    (219, 11, [8, -579, -459, -502, 415, 46, -356, 137, -7]),
    (1243, 12, [8, 544, 520, -225, 350, -135]),
    (3291, 13, [12, -388, 84, -478]),
    (7387, 13, [90, -114, 611, 6, -309, -242]),
    (731, 11, [8, -579, 22, -31]),
    (1755, 11, [-162, -598, 275, -299, 642, 415, -606, 388, 305, 434, 13]),
    (475, 11, [8, -579, -399, 184, 153, -531, -35, 29]),
    (1499, 12, [8, -579, -399, 415, -507, 396, -138, 13]),
    (3547, 13, [8, 544, -225, -757, -109]),
    (7643, 13, [8, -342, -399, -319, -740, -61, -757, -109]),
    (987, 13, [90, -346, 275, 519, 719, -389, -358, 468, 183, 528, -608, 139]),
    (5083, 13, [8, -579, -14]),
    (3035, 12, [8, -579, -399, 491, -109]),
    (2011, 11, [8, -579, -399, 211, 536, -46, -606, -420, -7]),
    (59, 7, [-162, -598, -248, -336, 513, 491, -14]),
    (123, 8, [8, -473, -167, -459, -502, 491, -14]),
    (251, 10, [8, 454, -685, 500, 61, 562, 271]),
    (763, 11, [8, 454, -685, 500, 211, 536, 284, -60, -7]),
    (1787, 11, [11, -140, -178, 491, -14])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk40_shape :
    leavesChunk40.length = 20 ∧
    (leavesChunk40.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk40_all :
    (leavesChunk40.all leafCheck) = true := by decide +kernel

theorem leavesChunk40_check :
    ∀ leaf ∈ leavesChunk40, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk40_all leaf hleaf

#print axioms leavesChunk40_check


/- R73 forest leaves chunk 41/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk41 : List (Nat × Nat × List Int) := [
    (507, 11, [8, -473, 251, -292, 498, 645, 247, 562, 271]),
    (1531, 11, []),
    (1019, 10, [8, -473, 251, -716, -37, 491, -14]),
    (7, 6, []),
    (39, 10, [8, -399, 491, -500, 426, -210, 373, -60, -7]),
    (551, 10, [8, -399, 491, -500, 426, -716, -37, 137, -7]),
    (295, 9, [8, -473, 394, -577, -331, -225, 426, 83, -14]),
    (167, 10, [12, 679, 637, 150, -718, 13]),
    (679, 10, [12, 679, 637, 150, -526, 219, 13]),
    (423, 10, [8, 224, 243, -225, 426, 83, -14]),
    (935, 10, [-162, -598, -248, -336, 513, 491, -500, 426, 99, -734, 123, -14]),
    (103, 8, [8, -473, -225, 426, 83, -14]),
    (231, 10, [8, -399, 509, 301, -253, -60, -7]),
    (743, 10, [8, 32, -399, 509, -209, 362, 385, -7]),
    (487, 9, [12, 679, 637, 219, 13]),
    (23, 8, [-162, -598, -139, 13]),
    (151, 11, [8, -32, 459, 631, 503, 23, -175, 152, -157]),
    (1175, 11, [12, -638, 527, 680, 13]),
    (663, 12, [8, -86, 310, 196, 654, -704, 46, 152, -157]),
    (2711, 12, [8, 152, -157])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk41_shape :
    leavesChunk41.length = 20 ∧
    (leavesChunk41.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk41_all :
    (leavesChunk41.all leafCheck) = true := by decide +kernel

theorem leavesChunk41_check :
    ∀ leaf ∈ leavesChunk41, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk41_all leaf hleaf

#print axioms leavesChunk41_check


/- R73 forest leaves chunk 42/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk42 : List (Nat × Nat × List Int) := [
    (1687, 11, [-162, -598, 321, 80, -147, 13]),
    (407, 11, [-162, -598, 616, -774, -742, 13]),
    (1431, 11, [108, 572, -486, -691, 120, 76, 549, 723, 438, -240, -60, -7]),
    (919, 10, [8, 283, -228, 120, 76, 549, 723, 438, -240, -60, -7]),
    (87, 7, []),
    (55, 10, [8, 631, 503, 494, -109]),
    (567, 10, [8, 631, 503, -121, 736, -430, 152, -157]),
    (311, 9, [8, 631, -502, -139, 736, -430, 152, -157]),
    (183, 8, []),
    (119, 8, [8, -32, -502, -262, -691, -86, -224, -411, 542, -663, 99, -734, -14]),
    (247, 9, []),
    (503, 10, [8, 99, -734, -14]),
    (1015, 12, [8, -209, 362, 385, -7]),
    (3063, 13, [57, -165, 73, -69, -103, 266]),
    (7159, 13, [-162, -598, -248, -336, 13]),
    (2039, 11, [57, -165, 393, -670, 171, 262, 211, -46, 649, -569, -109]),
    (15, 10, [8, -731, 341, -491]),
    (527, 12, [8, -399, 491, -145, 524, -83, -716, -37, 356, 385, -7]),
    (2575, 12, [8, 188, 470, 626, 629, 262, 491, -145, 524, -83, -716, -37, 356, 385, -7]),
    (1551, 11, [8, 631, -399, 491, -145, 524, -83, -716, -37, -774, -742, 13])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk42_shape :
    leavesChunk42.length = 20 ∧
    (leavesChunk42.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk42_all :
    (leavesChunk42.all leafCheck) = true := by decide +kernel

theorem leavesChunk42_check :
    ∀ leaf ∈ leavesChunk42, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk42_all leaf hleaf

#print axioms leavesChunk42_check


end R73Forest
