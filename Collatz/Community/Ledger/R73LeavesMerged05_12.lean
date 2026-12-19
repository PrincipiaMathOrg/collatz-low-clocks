/- R73 merged leaves05-12. Chunk04 landed separately as R73ForestLeaves04 and is excluded to avoid declaration clash. Identical declarations/statements to chunks05-12. No callback discharged alone. -/
import Collatz.Community.Ledger.R73ForestData

namespace R73Forest
/- R73 forest leaves chunk 5/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk05 : List (Nat × Nat × List Int) := [
    (2032, 11, [8, -55]),
    (8, 5, [582, -355, 698, 503, 137, -55]),
    (24, 8, [582, -355, 698, 503, -420, 409, -55]),
    (152, 8, [582, -355, -32, -459, -502, 247, 562, 271, -139, 13]),
    (88, 9, [8, -32, 503, -513, 336, 248, 157, -533, -55]),
    (344, 10, [8, 698, 503, 147, -80, -275]),
    (856, 10, [8, 698, 503, -546, -109]),
    (216, 9, [8, 698, 503, -139, 13]),
    (472, 9, [8, 698, 503, -420, 409, -55]),
    (56, 12, [8, 87, 86, 430, -736, 350, -135]),
    (2104, 12, [28, 410, 139, -271, -562, 430, -736, -533, -586, -60, -7]),
    (1080, 13, [8, -502, 303, 656, -55]),
    (5176, 13, [28, 410, 139, -271, -562, 430, -736, 350, -135]),
    (3128, 12, [8, 87, 86, -55]),
    (568, 12, [8, 87, 86, -333, 734, -14]),
    (2616, 12, [90, -153, -140, -178, -139, 606, -60, -7]),
    (1592, 13, [11, 110, 367]),
    (5688, 13, [8, 87, 86, -60, -7]),
    (3640, 12, [435, 138, 606, -589, -60, -7]),
    (312, 9, [8, 698, 503, 137, -717, 652, 385, -7])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk05_shape :
    leavesChunk05.length = 20 ∧
    (leavesChunk05.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk05_all :
    (leavesChunk05.all leafCheck) = true := by decide +kernel

theorem leavesChunk05_check :
    ∀ leaf ∈ leavesChunk05, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk05_all leaf hleaf

#print axioms leavesChunk05_check


/- R73 forest leaves chunk 6/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk06 : List (Nat × Nat × List Int) := [
    (184, 9, [8, 128, 25, -502, -210, -55]),
    (440, 12, [8, 128, 25, 691, -442, 350, -135]),
    (2488, 12, [8, 128, 25, -14]),
    (1464, 11, [8, 698, 503, 137, 385, -7]),
    (952, 10, [8, 672, -34, 137, 548, 703, -240, -55]),
    (120, 11, [8, 128, 25, 544, -778, 235]),
    (1144, 11, [8, 342, -501, -210, 760, -55]),
    (632, 10, [8, 698, 503, -420, 438, -240, -60, -7]),
    (376, 9, [8, 128, 25, -473, 457, -167, 235]),
    (248, 10, [8, 672, -34, 561, 656, -484, -507, 13]),
    (760, 10, [8, 672, -34, -491, 431, 295, -210, 373, -55]),
    (504, 11, [8, 734, -14]),
    (1528, 11, [8, -424, 499, -311]),
    (1016, 10, [8, 672, -34, 66, -667, 13]),
    (4, 10, [8, -7]),
    (516, 11, [8, 698, 503, 37, 716, 99, -123, 734, -14]),
    (1540, 11, [8, 324, -408, 251, 543, 444]),
    (260, 10, [8, 324, -408, 216, 251, 543, 444]),
    (772, 10, [104, -2, 73, -69]),
    (132, 8, [-162, -598, 491, 54, 734, -14])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk06_shape :
    leavesChunk06.length = 20 ∧
    (leavesChunk06.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk06_all :
    (leavesChunk06.all leafCheck) = true := by decide +kernel

theorem leavesChunk06_check :
    ∀ leaf ∈ leavesChunk06, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk06_all leaf hleaf

#print axioms leavesChunk06_check


/- R73 forest leaves chunk 7/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk07 : List (Nat × Nat × List Int) := [
    (68, 7, [8, 698, 503, 137, -7]),
    (36, 8, [8, -491, -275]),
    (164, 10, [8, -491, 137, -7]),
    (676, 10, [8, -491, 37, 716, -155, -14]),
    (420, 9, [8, -491, 37, 716, 83, -14]),
    (100, 7, [8, -491, 139, -513, 336, 248]),
    (20, 12, [8, 324, -408, 216, 86, 16, 100, -449, 180, 350, -135]),
    (2068, 12, [8, 324, -408, 216, 86, -449, 180, 350, -135]),
    (1044, 13, [8, -333, -123, 734, -14]),
    (5140, 13, [8, -313, -236, -474, 87, 86, -449, 180, 350, -135]),
    (3092, 13, [8, -238, -293, -227, -716, -37, 666, -77, 13]),
    (7188, 14, [8, -491, -266]),
    (15380, 14, [-162, -598]),
    (532, 12, [8, -491, 44, -149, 178, 140, -271, -562, 509, 430, -736, 650, -109]),
    (2580, 14, [8, -424, -312, 86, 562, 271, 66, 211, 536, -606, 666, -77, 13]),
    (10772, 15, [8, -491, -139, -706, 13]),
    (27156, 15, [8, -32, 503, -420, -7]),
    (6676, 14, [8, -313, 579, 86, 666, -77, 13]),
    (14868, 14, [-162, -598, 51, 257, 98, -109]),
    (1556, 11, [8, 324, -408, 216, 87, 86, -449, 180, 350, -135])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk07_shape :
    leavesChunk07.length = 20 ∧
    (leavesChunk07.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk07_all :
    (leavesChunk07.all leafCheck) = true := by decide +kernel

theorem leavesChunk07_check :
    ∀ leaf ∈ leavesChunk07, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk07_all leaf hleaf

#print axioms leavesChunk07_check


/- R73 forest leaves chunk 8/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk08 : List (Nat × Nat × List Int) := [
    (276, 10, [12, -639, 680, -271, -562, 655, -507, 666, -77, 13]),
    (788, 11, [8, 596, 621, -333, -123, 734, -14]),
    (1812, 11, [8, -673, -394, 457, -489, -543, 235]),
    (148, 8, [-162, -598, -258, 440, -460, -139, 666, -77, 13]),
    (84, 10, [-162, -598, -258, 89, -139, 666, -77, 13]),
    (596, 11, [-162, -598, -258, 606, 46, 551, -356, 430, -736, 95, 105, -449, 180, 350, -135]),
    (1620, 12, [8, 95, 105, -449, 180, 350, -135]),
    (3668, 12, [-162, -598, -258, 440, -460, -513, 336, 248]),
    (340, 11, [8, -449, 180, 350, -135]),
    (1364, 12, [8, 64, 631, 503, 138, -410, -28]),
    (3412, 12, [8, 581, -780, -252]),
    (852, 10, [-162, -598, -258, 440, -460, -139, -689, 13]),
    (212, 12, [8, -491, 84, -478, 675, -45]),
    (2260, 12, [8, -401, -372, -429, 16, 100, -27, 180, 350, -135]),
    (1236, 11, [8, 596, 621, -716, -37, 675, -45]),
    (724, 11, [8, -491, 84, -478, -139, 666, -77, 13]),
    (1748, 11, [8, -424, -234, 411, 87, -338, 33, 533, 95, 105, -449, 180, 350, -135]),
    (468, 11, [8, 596, 621, -716, -37, 675, -45]),
    (1492, 11, [8, -491, 84, -478, -139, 707, -404, 528, -708, 13]),
    (980, 10, [8, -777, -408, 216, 87, 692, -268, -465, -691, 95, 105, -449, 180, 350, -135])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk08_shape :
    leavesChunk08.length = 20 ∧
    (leavesChunk08.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk08_all :
    (leavesChunk08.all leafCheck) = true := by decide +kernel

theorem leavesChunk08_check :
    ∀ leaf ∈ leavesChunk08, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk08_all leaf hleaf

#print axioms leavesChunk08_check


/- R73 forest leaves chunk 9/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk09 : List (Nat × Nat × List Int) := [
    (52, 10, [8, -424, -312, 411, -716, -37, -420, -7]),
    (564, 11, [8, 180, 350, -135]),
    (1588, 12, [8, 533, 180, 350, -135]),
    (3636, 13, [90, -595, -747, -594, -231, -376, 13]),
    (7732, 13, [8, -46, -606, 137, 634, -7]),
    (308, 9, [8, 429, 54, 437, 734, -14]),
    (180, 11, [8, -702, -7]),
    (1204, 11, [-162, -598, -258, -139, 37, 716, 99, -123, 734, -14]),
    (692, 10, [8, 64, 699, 491, 54, 437, 734, -14]),
    (436, 11, [8, -313, -236, -696, 503, 137, 634, 385, -7]),
    (1460, 13, [8, 64, 699, 51, -257, -390, -275]),
    (5556, 13, [8, 698, 490, -715, 503]),
    (3508, 12, [-162, -598, 606, -60, -7]),
    (948, 12, [8, 64, 699, 606, -303, 562, 271, 147, -80, -275]),
    (2996, 12, [8, 64, 699, 491, 559, -45]),
    (1972, 11, [8, -209, 362, -634, -7]),
    (116, 12, [-162, -598, -258, -594, -231, 666, -77, 13]),
    (2164, 12, [8, -491, 742, 774, 211, -46, -606, 13]),
    (1140, 13, [-162, -598, -258, -271, -562, 71, 37, 716, 477, -14]),
    (5236, 13, [90, -531, -35])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk09_shape :
    leavesChunk09.length = 20 ∧
    (leavesChunk09.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk09_all :
    (leavesChunk09.all leafCheck) = true := by decide +kernel

theorem leavesChunk09_check :
    ∀ leaf ∈ leavesChunk09, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk09_all leaf hleaf

#print axioms leavesChunk09_check


/- R73 forest leaves chunk 10/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk10 : List (Nat × Nat × List Int) := [
    (3188, 12, [-162, -598, -258, 72, -207, 668, 13]),
    (628, 13, [8, 596, 621, -14]),
    (4724, 13, [8, 350, -135]),
    (2676, 12, [90, 767, -660, -531, -35]),
    (1652, 14, [8, 772, 123, -14]),
    (9844, 14, [8, 596, 621, -123, 734, -14]),
    (5748, 13, [-162, -598, -258, -594, 13]),
    (3700, 13, [-162, -598, 275, 303, -552, -507, 37, 716, 83, -14]),
    (7796, 13, [-162, -598, -258, -594, -231, -376, 13]),
    (372, 12, [8, 596, 621, -86, 692, -669, -671, -60, -385, -634, -7]),
    (2420, 12, [8, 596, 621, 99, -123, 734, -14]),
    (1396, 12, [8, -491, 15, -785, 606, 46, 551, -634, -7]),
    (3444, 12, [-162, -598, -139, 666, -77, 13]),
    (884, 10, [8, -491, -256, 37, 716, 99, -123, 734, -14]),
    (244, 10, [-162, -598, 147, -80, -275]),
    (756, 10, [8, -491, 399, 648, 666, -77, 13]),
    (500, 12, [8, -424, -579, 474, 127, 59, 368, -252]),
    (2548, 12, [8, 698, 503, 666, -77, 13]),
    (1524, 11, [8, 95, 105, 180, 350, -135]),
    (1012, 11, [-162, -598, 147, -80, -275])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk10_shape :
    leavesChunk10.length = 20 ∧
    (leavesChunk10.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk10_all :
    (leavesChunk10.all leafCheck) = true := by decide +kernel

theorem leavesChunk10_check :
    ∀ leaf ∈ leavesChunk10, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk10_all leaf hleaf

#print axioms leavesChunk10_check


/- R73 forest leaves chunk 11/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk11 : List (Nat × Nat × List Int) := [
    (2036, 11, [8, 698, 503, 507, 201, -303, 147, -80, -275]),
    (12, 6, [582, -355, 698, 503, 562, 271, -139, 666, -77, 13]),
    (44, 8, [90, 68, -531, -35]),
    (172, 9, [8, -491, 666, -77, 13]),
    (428, 12, [90, -153, -140, -178, 265]),
    (2476, 12, [8, 137, 634, 385, 60, 241, -773, -783, -27, -413, -105, -95, -109]),
    (1452, 11, [8, 562, 271, -139, 707, -404, 273, 358, -410, -28, 45, 350, -135]),
    (940, 10, [8, 137, 634, -7]),
    (108, 8, [8, -491, 666, -77, 13]),
    (236, 8, [8, -491, 137, 634, -7]),
    (28, 9, [8, 491, 350, -135]),
    (284, 10, [8, -210, -614, 288, -7]),
    (796, 10, [8, 138, 562, 271, -139, -706, 13]),
    (156, 9, [8, -410, -28]),
    (412, 9, [8, -210, -614, 288, -7]),
    (92, 10, [12, 491, 54, -333, 123, -14]),
    (604, 10, [582, -355, 581, -780, -399, 37, 716, -155, 123, -14]),
    (348, 11, [582, -355, -491, 137, 634, -362, 317, -7]),
    (1372, 11, [12, 491, 350, -135]),
    (860, 11, [582, -355, 314, -781, -333, 734, -14])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk11_shape :
    leavesChunk11.length = 20 ∧
    (leavesChunk11.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk11_all :
    (leavesChunk11.all leafCheck) = true := by decide +kernel

theorem leavesChunk11_check :
    ∀ leaf ∈ leavesChunk11, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk11_all leaf hleaf

#print axioms leavesChunk11_check


/- R73 forest leaves chunk 12/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk12 : List (Nat × Nat × List Int) := [
    (1884, 11, [582, -355, 314, -781, -54, -491, 37, 716, -155, 734, -14]),
    (220, 9, [582, -355, 698, 503, 562, 271, 364, -56, 666, -77, 13]),
    (476, 9, [582, -355, 698, 503, 562, 271, -139, 666, -77, 13]),
    (60, 8, [582, -355, 698, 503, 37, 716, -155, 734, -14]),
    (188, 9, [582, -355, -313, 341, 772, 734, -14]),
    (444, 11, [12, -638, -527, 219, 297, -530]),
    (1468, 11, [8, -210, 373, 264, 750, 241, -773, -7]),
    (956, 12, [8, 324, 292, 734, -14]),
    (3004, 12, [104, -2]),
    (1980, 11, [582, -355, 175, 284, 241, -773, 506, -7]),
    (124, 7, [582, -355, -716, -37, 562, 271, -139, 666, -77, 13]),
    (2, 12, [8, 778, 251, -425, -663, 491, 123, -14]),
    (2050, 12, [8, 123, -14]),
    (1026, 11, [8, -693, -425, -663, 491, 123, -14]),
    (514, 10, [8, -473, -684, 576, 577, -394, 203, -222, 734, -14]),
    (258, 12, [57, -165, -60, -7]),
    (2306, 12, [8, 132, -695, -753, -730, -245, -226, 734, -14]),
    (1282, 11, [8, 203, -166, 123, -14]),
    (770, 14, [8, -693, -222, 734, -14]),
    (8962, 14, [125, 142, -15, 84, -478, 734, -14])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk12_shape :
    leavesChunk12.length = 20 ∧
    (leavesChunk12.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk12_all :
    (leavesChunk12.all leafCheck) = true := by decide +kernel

theorem leavesChunk12_check :
    ∀ leaf ∈ leavesChunk12, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk12_all leaf hleaf

#print axioms leavesChunk12_check


end R73Forest
