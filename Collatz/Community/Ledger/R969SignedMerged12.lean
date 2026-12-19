/- R969 merged signed leaves. Identical declarations/statements to R969SignedLeaves12A.lean, R969SignedLeaves12B.lean; merged only to cut poller submissions. No callback discharged by this file alone. -/
import Collatz.Community.Ledger.R969HelperIndex

namespace R969Forest
-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 pattern lean-07341076766a / lean-4ca348f94da8).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone.
-- Efficiency: leafCheckFast (balanced helper-index tree, proved
-- equal to leafCheck helpers under the shape bounds below).


set_option maxHeartbeats 2000000 in
/-- Branch z = 12 mod 16 signed leaves part A (50 leaves). -/
def leaves12A : List (Nat × Nat × List Int) := [
    (12, 1024, [92, 707, -569, 506, -509]),
    (524, 2048, [794, -638]),
    (1548, 2048, [-655, -651, -853, -784, -788, -619, -774, -773, -772, -571]),
    (268, 2048, [794, -638]),
    (1292, 4096, [92, -571]),
    (3340, 4096, [92, 707, -569, 506, -509]),
    (780, 2048, [92, 707, -569, 506, -509]),
    (1804, 8192, [459, -443]),
    (5900, 8192, [92, 523, -525, -1040, -1138, 933, 1168, 481, 498, 707, -569, 506, -509]),
    (3852, 4096, [92, 346, -703, -810, -864, -571]),
    (140, 16384, [92, 730, -1040, -1138, -545]),
    (8332, 16384, []),
    (4236, 8192, [560, -346, -224, 465, -448, -571]),
    (2188, 8192, []),
    (6284, 32768, [560, -346, 707, -569, 506, -509]),
    (22668, 65536, [92, 680, -526, -986]),
    (55436, 65536, [92, -311, -293, -747, -104, -569, 506, -509]),
    (14476, 131072, [529, -524, 522, 800, 798, 429, -432, -454, 730, 701, -925, -735, 1091, -723, 548, 506, -509]),
    (80012, 131072, [92, -701, 445, -461, -487, -474]),
    (47244, 65536, [529, -524, 522, -799, -576, 730, 701, -784, -788, 318, -323, -498, -481, -545]),
    (30860, 65536, [92, -564, -883, -498, -481, -569, 506, -509]),
    (63628, 65536, [-655, -651, -488, -480, 707, -569, 506, -509]),
    (1164, 4096, []),
    (3212, 4096, [92, -489, -860, 707, -569, 506, -509]),
    (652, 4096, [-655, -651, 603, -605, -224, 257, -545]),
    (2700, 8192, [1076, -1004, -224, 257, -545]),
    (6796, 8192, [560, 639, -784, -788, -495, 257, -545]),
    (1676, 2048, [560, -346, -774, -773, -772, 448, -465, 257, -545]),
    (396, 512, [92, 707, -569, 506, -509]),
    (76, 256, [92, 789, 779, 506, -509]),
    (204, 256, [92, -703, 465, -448, -571]),
    (44, 64, [459, -443]),
    (28, 64, [92, 1140, -571]),
    (60, 128, [459, -443]),
    (124, 8192, [92, -1125, -614, -727, -545]),
    (4220, 8192, [92, 767, 768, -811, 465, -448, 476, -545]),
    (2172, 4096, [-655, -651, 707, 505, -509]),
    (1148, 4096, [-655, -651, 978, 703, 811, 476, -545]),
    (3196, 4096, [92, 767, 768, -811, -866, -1045, 465, -448, 476, -545]),
    (636, 1024, [-655, -651, -853]),
    (380, 1024, [-655, -651, -853, -784, -788, 707, 505, -509]),
    (892, 1024, [-655, -651, -853, -562, 715, 714, -710]),
    (252, 2048, [-655, -651, -853, -784, -788, 892, -1098, -1084, 822, -1079, 465, -448, 476, -545]),
    (1276, 4096, [-655, -651, -853, -784, -788, -498, -481, -104, 1138, 1040, -1084, 822, -1079, 465, -448, 476, -545]),
    (3324, 4096, [459, -443, -784, -788, -1084, 822, -1079, 465, -448, 476, -545]),
    (764, 2048, [459, -443, -784, -788, 707, -649, 465, -448, 476, -545]),
    (1788, 2048, [-655, -651, -853, -784, -788, -1040, -1138, -818, 465, -448, 476, -545]),
    (508, 1024, [-655, -651, 707, -649, 465, -448, 476, -545]),
    (1020, 8192, [-655, -651, -498, -481, -175, 1138, 1040, -1084, 822, 1116, -501, -545]),
    (5116, 8192, [-655, -651, 707, 505, -509])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves12A_shape :
    (leaves12A.all fun leaf =>
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1168)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves12A_check :
    (leaves12A.all (leafCheck helpers)) = true := by
  have hfast : (leaves12A.all leafCheckFast) = true := by decide +kernel
  rw [List.all_eq_true] at hfast ⊢
  intro leaf hleaf
  have hs := List.all_eq_true.mp leaves12A_shape leaf hleaf
  have hshape : ∀ j ∈ leaf.2.2, 1 ≤ j.natAbs ∧ j.natAbs ≤ 1168 := by
    intro j hj
    have hj' := List.all_eq_true.mp hs j hj
    simpa using hj'
  rw [← leafCheckFast_eq hshape]
  exact hfast leaf hleaf

#print axioms leaves12A_check

-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 pattern lean-07341076766a / lean-4ca348f94da8).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone.
-- Efficiency: leafCheckFast (balanced helper-index tree, proved
-- equal to leafCheck helpers under the shape bounds below).


set_option maxHeartbeats 2000000 in
/-- Branch z = 12 mod 16 signed leaves part B (8 leaves). -/
def leaves12B : List (Nat × Nat × List Int) := [
    (3068, 8192, [92, -564, 480, 488, -1040, -1138, -748, -779, -789, 465, -448, 476, -545]),
    (7164, 16384, [92, -564, 480, 488, 707, 505, -509]),
    (15356, 16384, [92, -564, 480, 488, 343, -126, 818, 940, -104, -748, -779, -789, 465, -448, 476, -545]),
    (2044, 16384, [92, 999, 1162]),
    (10236, 16384, [-655, -651, 707, 748, 104, 1139, 505, -509]),
    (6140, 16384, [-655, -651, 707, 538, -818, 465, -448, 476, -545]),
    (14332, 16384, [-655, -651, 707, -548, 465, -448, 476, -545]),
    (4092, 4096, [92, 767, 768, 476, -545])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves12B_shape :
    (leaves12B.all fun leaf =>
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1168)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves12B_check :
    (leaves12B.all (leafCheck helpers)) = true := by
  have hfast : (leaves12B.all leafCheckFast) = true := by decide +kernel
  rw [List.all_eq_true] at hfast ⊢
  intro leaf hleaf
  have hs := List.all_eq_true.mp leaves12B_shape leaf hleaf
  have hshape : ∀ j ∈ leaf.2.2, 1 ≤ j.natAbs ∧ j.natAbs ≤ 1168 := by
    intro j hj
    have hj' := List.all_eq_true.mp hs j hj
    simpa using hj'
  rw [← leafCheckFast_eq hshape]
  exact hfast leaf hleaf

#print axioms leaves12B_check

end R969Forest
