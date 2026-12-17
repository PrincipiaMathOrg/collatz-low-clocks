/- R73 merged leaves. Identical declarations/statements to R73ForestLeaves23.lean, R73ForestLeaves24.lean, R73ForestLeaves25.lean, R73ForestLeaves26.lean, R73ForestLeaves27.lean, R73ForestLeaves28.lean, R73ForestLeaves29.lean, R73ForestLeaves30.lean, R73ForestLeaves31.lean, R73ForestLeaves32.lean; merged only to cut poller submissions. No callback discharged by this file alone. -/
import Collatz.Community.Ledger.R73ForestData

namespace R73Forest
/- R73 forest leaves chunk 23/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk23 : List (Nat × Nat × List Int) := [
    (582, 11, [8, 128, 25, -132, -300, 503, 84, -478, -271, -562, 115, 98, -109]),
    (1606, 11, [8, 736, -430, 98, -109]),
    (326, 9, [8, -208, -397, 691, 627, 690]),
    (198, 10, [8, 393, 627, 690]),
    (710, 10, [8, -208, -397, 54, -14]),
    (454, 11, [8, -27, 246, 399, -733, 545, 332, 361, -14]),
    (1478, 11, [8, -27, 246, 502, 503]),
    (966, 10, [8, 128, 25, -132, -300, 503, -690, 644, -691, -115, 562, 271, 624, -558, 177, -275]),
    (38, 10, [8, 128, 25, -194, -778, -132, -97, -133, 236, 313, -134, 503, 54, 123, -14]),
    (550, 11, [8, 324, -132, -97, -133, 236, 313, 352, 315, -246, 27, 190, 223, -534]),
    (1574, 13, [8, 324, 503, -258, 147, -80, -249, -168, 178, 140, 103, 69, -73]),
    (5670, 14, [141, -1, 186, -329, 190, 223, -534]),
    (13862, 14, [141, -1, -271, -562, 115, 190, 223, -534]),
    (3622, 12, [8, 393, -488, -764, 187, -410, -28]),
    (294, 9, [8, 87, 329, -186, 691, -644, 690, -503, -502, -109]),
    (166, 11, [8, 87, 733, -399, -27, 246, -109]),
    (1190, 12, [8, 87, 329, -186, 678, 659, -563, 219, -275]),
    (3238, 12, [8, -428, 123, -14]),
    (678, 10, [8, 733, -399, 491, -428, -734, 123, -14]),
    (422, 9, [8, 324, 329, -186, 54, 123, -14])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk23_shape :
    leavesChunk23.length = 20 ∧
    (leavesChunk23.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk23_all :
    (leavesChunk23.all leafCheck) = true := by decide +kernel

theorem leavesChunk23_check :
    ∀ leaf ∈ leavesChunk23, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk23_all leaf hleaf

#print axioms leavesChunk23_check


/- R73 forest leaves chunk 24/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk24 : List (Nat × Nat × List Int) := [
    (102, 11, [8, 65, 664, -314, -14]),
    (1126, 11, [8, 86, -339, 310, 678, -138, 98, -109]),
    (614, 10, [8, 86, -203, -20, 98, -109]),
    (358, 11, [8, -422, 690, 678, -138, 98, -109]),
    (1382, 11, [8, 86, -339, 599, -488, 98, -109]),
    (870, 10, [8, 86, -339, 310]),
    (230, 10, [8, 128, 25, 521, -308, 111, -157]),
    (742, 10, [8, 87, 86, -339, 188, -407, -752, 423, -691, 54, 123, -14]),
    (486, 10, [8, 87, 399, 384, 32, 698, 503, -690, 423, -691, 54, 123, -14]),
    (998, 10, [8, 222, -339, 188, -407, -574, -472, 54, 123, -14]),
    (22, 9, [8, 87, -18, 360]),
    (278, 9, [8, -413, 27, 190, 223, -534]),
    (150, 9, [8, 502, 503, 430, -736, 190, 223, -534]),
    (406, 9, [8, 87, 323, 465, -215, 284, 653, 190, 223, -534]),
    (86, 9, [108, 329, -186, 430, -736, 190, 223, -534]),
    (342, 9, [8, 502, 503, 430, -736, 190, 223, -534]),
    (214, 8, [8, 87, -18, 360]),
    (54, 9, [8, 87, -733, -134, -537, -32, 503, 233, -78]),
    (310, 10, [8, 87, -422, -626, -215]),
    (822, 10, [108, 626, -487, 202, -291, -215])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk24_shape :
    leavesChunk24.length = 20 ∧
    (leavesChunk24.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk24_all :
    (leavesChunk24.all leafCheck) = true := by decide +kernel

theorem leavesChunk24_check :
    ∀ leaf ∈ leavesChunk24, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk24_all leaf hleaf

#print axioms leavesChunk24_check


/- R73 forest leaves chunk 25/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk25 : List (Nat × Nat × List Int) := [
    (182, 11, [12, -50, 256, 177, 416, 609, -275]),
    (1206, 11, [8, 166, 497, -204, 675, -45]),
    (694, 12, [8, 26, -48, -154, -143, 632, -109]),
    (2742, 13, [8, 736, -430, 509, -112, 562, 271, 138, 13]),
    (6838, 13, [571, -369, 138, 13]),
    (1718, 11, [12, -50, 775, 161, 138, 13]),
    (438, 10, [8, 87, -422, -626, -215]),
    (950, 13, [8, 430, -736, -296, 591]),
    (5046, 14, [8, 575, -311, -175, -27, -246, -449, 350, -135]),
    (13238, 14, [39, -10, 488, -347, 262, 211, -280, 402, 413, 180, -45]),
    (2998, 12, [8, 87, -399, 736, -430, 509, -230, 562, 271, -594, 336, 248]),
    (1974, 11, [12, -50, 256, -594, 336, 248]),
    (118, 11, [8, -426, -245, -226, 123, -14]),
    (1142, 11, [39, -10]),
    (630, 11, [108, -18, 360]),
    (1654, 11, [-162, -598, -140, -178, -746, -276, -594, 336, 248]),
    (374, 12, []),
    (2422, 12, [12, -638, -639, -751, -439, 680, 138, 13]),
    (1398, 11, [4]),
    (886, 10, [39, -10])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk25_shape :
    leavesChunk25.length = 20 ∧
    (leavesChunk25.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk25_all :
    (leavesChunk25.all leafCheck) = true := by decide +kernel

theorem leavesChunk25_check :
    ∀ leaf ∈ leavesChunk25, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk25_all leaf hleaf

#print axioms leavesChunk25_check


/- R73 forest leaves chunk 26/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk26 : List (Nat × Nat × List Int) := [
    (246, 11, [39, -10, 221, -392, -436]),
    (1270, 13, [8, 675, -45]),
    (5366, 13, [57, -165, 118, -42, -140, -178, 675, -45]),
    (3318, 12, [39, -10]),
    (758, 11, [8, 573, -267, 310, 37, 716, 83, -14]),
    (1782, 11, [8, 156, -491, 303, 319, 430, -736, 210, 551, 533, -109]),
    (502, 10, [8, 87, -422, -626, -574, -472, -503, -698, 537, 134, -399, 666, -77, 13]),
    (1014, 11, [8, 87, 303, -484, -507, 416, 609, -275]),
    (2038, 12, [8, 95, 105, 373, 241, -773, -109]),
    (4086, 12, [108, 329, -186]),
    (14, 9, [8, -491, 399, -733, 698, 503]),
    (270, 10, [8, 324, -87, -138, -275]),
    (782, 11, [12, 666, -77, 13]),
    (1806, 11, [12, -50, 256, 707, -404, 666, -77, 13]),
    (142, 9, [12, -638, -554, -275]),
    (398, 9, [108, 291, -202, 644, -691, -341, -475, -400, 350, -135]),
    (78, 8, [12, 666, -77, 13]),
    (206, 8, [12, -138, -275]),
    (46, 10, [8, 325, -581, 698, 503, 278, -727]),
    (558, 11, [8, 132, 348, 491, -60, -7])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk26_shape :
    leavesChunk26.length = 20 ∧
    (leavesChunk26.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk26_all :
    (leavesChunk26.all leafCheck) = true := by decide +kernel

theorem leavesChunk26_check :
    ∀ leaf ∈ leavesChunk26, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk26_all leaf hleaf

#print axioms leavesChunk26_check


/- R73 forest leaves chunk 27/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk27 : List (Nat × Nat × List Int) := [
    (1582, 11, [8, 128, 25, -612, 381, -87, 138, 336, 248]),
    (302, 10, [12, -50, 775, 219, -271, -562, -247, 137, -7]),
    (814, 10, [8, -123, 734, -14]),
    (174, 12, [108, -250, 690, -258, -257, 72, -207, 668, -220, 274, -275]),
    (2222, 12, [12, 640, 365, -275]),
    (1198, 13, [12, 298, 365, -275]),
    (5294, 13, [12, -247, -724, -467, -373, -60, -7]),
    (3246, 12, [8, 734, -14]),
    (686, 10, [8, 733, -399, 190, 223, -534]),
    (430, 9, [8, 733, -399, 756, 734, -14]),
    (110, 7, [8, 733, -399, -341, -475, 698, 503]),
    (30, 9, [8, 734, -14]),
    (286, 9, [57, -165, 118, -42, -60, -7]),
    (158, 10, [8, 128, 25, -731, 341, 491, 734, -14]),
    (670, 10, [8, 734, -14]),
    (414, 10, [8, 128, 25, -87, -60, -7]),
    (926, 11, [8, 128, 25, 332, 307, -596, 734, -14]),
    (1950, 11, [8, 128, 25, -87, 138, 13]),
    (94, 10, [8, 733, -269, 502, 503, 37, 716, 83, -123, 734, -14]),
    (606, 11, [-162, -598, -565, 540, -410, -28])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk27_shape :
    leavesChunk27.length = 20 ∧
    (leavesChunk27.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk27_all :
    (leavesChunk27.all leafCheck) = true := by decide +kernel

theorem leavesChunk27_check :
    ∀ leaf ∈ leavesChunk27, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk27_all leaf hleaf

#print axioms leavesChunk27_check


/- R73 forest leaves chunk 28/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk28 : List (Nat × Nat × List Int) := [
    (1630, 11, [-162, -598, 211, -280, 115, 430, -736, 650, -109]),
    (350, 11, [-162, -598, 72, -207, 668, -421, -220, 274, 430, -736, 650, -109]),
    (1374, 12, [8, 733, 503, 37, 716, 83, -123, 734, -14]),
    (3422, 12, [8, 195, -721, -87, 429, 65, -722, -24, 123, -14]),
    (862, 11, [57, -165, 118, -42, 734, -14]),
    (1886, 11, [8, 733, -151, 532, 123, -14]),
    (222, 10, [8, 733, -399, 502, 503, 37, 716, -155, -123, 734, -14]),
    (734, 10, [8, 733, -399, 491, 518, 333, 734, -14]),
    (478, 9, [8, 733, -399, 502, 503, 37, 716, 83, -123, 734, -14]),
    (62, 8, [57, -165, 118, -42, -594, 336, 248]),
    (190, 8, [8, 128, 25, -602, -466, -443, 251, -87, 691, -644, 690]),
    (126, 7, [-162, -598, -594, 336, 248]),
    (1, 8, [125, 142, 743, -744, -15, 13]),
    (129, 9, [12, 593, 439, 680, 13]),
    (385, 9, [12, 527, 439, 680, 13]),
    (65, 10, [12, -15, 13]),
    (577, 11, [12, 593, 680, 13]),
    (1601, 11, [12, 593, 439, 680, 13]),
    (321, 10, [12, 593, 439, 680, 13]),
    (833, 10, [12, 593, 680, 13])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk28_shape :
    leavesChunk28.length = 20 ∧
    (leavesChunk28.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk28_all :
    (leavesChunk28.all leafCheck) = true := by decide +kernel

theorem leavesChunk28_check :
    ∀ leaf ∈ leavesChunk28, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk28_all leaf hleaf

#print axioms leavesChunk28_check


/- R73 forest leaves chunk 29/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk29 : List (Nat × Nat × List Int) := [
    (193, 11, [-162, -598, -513, 13]),
    (1217, 11, [8, 32, -399, 606, -303, -124, -317, -7]),
    (705, 11, [57, -165, 72, -344, 220, 13]),
    (1729, 11, [12, 593, -527, 680, 13]),
    (449, 11, [12, 439, 680, 13]),
    (1473, 12, [57, -165, 72, -344, -709, 668, -421, 13]),
    (3521, 12, [8, -18, 599, -600, -691, -60, -385, -7]),
    (961, 10, [8, 32, 698, 300, -631, -459, -399, 507, 484, 137, -55]),
    (33, 11, [8, -673, -457, -225, -698, 475, 341, 402, -606, 741, 255, -304, 320, -139, 13]),
    (1057, 11, [57, -165]),
    (545, 11, [-162, -598, -139, 13]),
    (1569, 11, [57, -165, -139, 13]),
    (289, 9, [-162, -598, -140, -178, -36, 257, 258]),
    (161, 10, [125, 142, -744, -15, 13]),
    (673, 12, [8, 86, -203, -399, 54, 734, -14]),
    (2721, 12, [12, -439, 564, 680, 13]),
    (1697, 12, [-162, -598, -177, -306]),
    (3745, 12, [-162, -598]),
    (417, 9, [-162, -598, -140, -178, 416, 609, -275]),
    (97, 10, [125, 142, 539, -15, 13])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk29_shape :
    leavesChunk29.length = 20 ∧
    (leavesChunk29.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk29_all :
    (leavesChunk29.all leafCheck) = true := by decide +kernel

theorem leavesChunk29_check :
    ∀ leaf ∈ leavesChunk29, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk29_all leaf hleaf

#print axioms leavesChunk29_check


/- R73 forest leaves chunk 30/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk30 : List (Nat × Nat × List Int) := [
    (609, 10, [8, 622, -237, -138, 13]),
    (353, 9, [125, 142, -15, 13]),
    (225, 9, [12, -638, 388, 680, 13]),
    (481, 9, [-162, -598, -140, -178, -36, 257, 258, 681, 177, 13]),
    (17, 10, [12, -527, -493, 761, 219, 13]),
    (529, 11, [8, -491, 13]),
    (1553, 11, [8, 630, -94, 300, -631, -459, -399, 13]),
    (273, 12, [8, -602, -216, -132, -399, -138, 13]),
    (2321, 12, [8, 579, 516, -189, -132, -399, -138, 13]),
    (1297, 13, [8, 350, -135]),
    (5393, 13, [8, 579, 516, -308, -138, 13]),
    (3345, 12, [12, 593, 680, 13]),
    (785, 10, [8, -491, -138, 13]),
    (145, 8, [8, 579, -144, -399, -138, 13]),
    (81, 8, [-162, -598, -271, -562, -247, -484, -507, 491, 83, -14]),
    (209, 8, [8, -491, 13]),
    (49, 10, [90, 765, 711, -541, -277, 611, 6]),
    (561, 10, [582, -355, -399, 491, 284, -60, -385, -7]),
    (305, 10, [125, 142, 743, 539, -705, 219, 13]),
    (817, 10, [8, 459, 32, -399, 491, -550, 737, -7])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk30_shape :
    leavesChunk30.length = 20 ∧
    (leavesChunk30.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk30_all :
    (leavesChunk30.all leafCheck) = true := by decide +kernel

theorem leavesChunk30_check :
    ∀ leaf ∈ leavesChunk30, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk30_all leaf hleaf

#print axioms leavesChunk30_check


/- R73 forest leaves chunk 31/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk31 : List (Nat × Nat × List Int) := [
    (177, 10, [90, -712, 611, 6]),
    (689, 10, [8, 734, -14]),
    (433, 10, [11, -140, -178, 89, 13]),
    (945, 10, [-162, -598, -139, -138, 13]),
    (113, 7, [8, 459, 631, -300, -698, -399, 13]),
    (9, 4, [12, -638, 680, 13]),
    (5, 11, [8, 579, -502, 399, -155, -14]),
    (1029, 11, [8, -349, -355, -32, -502, 13]),
    (517, 11, [8, -673, -577, -167, 488, -286, 380, 292, 601, -720, -281, -139, -706, 666, -77, 13]),
    (1541, 11, [8, 579, 292, 601, -720, -281, 211, 536, -210, -7]),
    (261, 9, [12, -638, -527, 219, 13]),
    (133, 10, [125, 142, -744, 539, -138, 13]),
    (645, 10, [104, -2, 662, -131]),
    (389, 10, [104, -2, 130, -126]),
    (901, 10, [8, 579, 341, -155, -14]),
    (69, 8, [12, -638, -527, 219, 13]),
    (197, 10, [90, -747, -625, -748, -35]),
    (709, 10, [8, -673, -577, 345, -331, -225, -87, 498, -499, 424, 211, 536, -484, -507, 303, 284, -7]),
    (453, 11, [8, -252]),
    (1477, 11, [8, 579, -731, 341, -399, 76, -240, -302, 284, -7])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk31_shape :
    leavesChunk31.length = 20 ∧
    (leavesChunk31.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk31_all :
    (leavesChunk31.all leafCheck) = true := by decide +kernel

theorem leavesChunk31_check :
    ∀ leaf ∈ leavesChunk31, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk31_all leaf hleaf

#print axioms leavesChunk31_check


/- R73 forest leaves chunk 32/47 (20 of 933 leaves,
   signed helper paths, BFS-generated and exact-replayed; payload
   n-0f83259de8, kelvinleung component method).  Standalone apart
   from the R73ForestData checker chunk.  No callback discharged
   by this file alone. -/


set_option maxHeartbeats 8000000 in
def leavesChunk32 : List (Nat × Nat × List Int) := [
    (965, 11, [90, -747, -625, -748, -35]),
    (1989, 12, [90, -747, -68, -35]),
    (4037, 12, [12, 527, -138, 13]),
    (37, 6, [12, -638, 680, 13]),
    (21, 7, [12, 219, 13]),
    (85, 8, [12, -638, 680, 13]),
    (213, 10, [39, -10, 57, -165]),
    (725, 10, []),
    (469, 10, [8, -194, -244, 444]),
    (981, 11, [90, 711, -271, -562, 23, 430, -736, -7]),
    (2005, 11, [12, -638, -527, -493, 761, -138, 13]),
    (53, 10, [-162, -598, 367, 28, 410, -187, 764]),
    (565, 10, [-162, -598, 178, 140, 277, 541, 28, 410, 641, -514, -187, 764]),
    (309, 11, [-162, -598, 367, 515, 6]),
    (1333, 11, [-163, 52]),
    (821, 10, [8, -399, -124, -23, -536, -211, 139]),
    (181, 8, [12, 219, 13]),
    (117, 7, [12, -638, 680, 13]),
    (13, 5, [12, -638, 680, 13]),
    (29, 12, [8, -473, -684, 576, 87, 601, 424])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk32_shape :
    leavesChunk32.length = 20 ∧
    (leavesChunk32.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 19) &&
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 789)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk32_all :
    (leavesChunk32.all leafCheck) = true := by decide +kernel

theorem leavesChunk32_check :
    ∀ leaf ∈ leavesChunk32, leafCheck leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp leavesChunk32_all leaf hleaf

#print axioms leavesChunk32_check


end R73Forest
