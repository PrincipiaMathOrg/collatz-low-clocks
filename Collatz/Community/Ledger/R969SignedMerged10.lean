/- R969 merged signed leaves. Identical declarations/statements to R969SignedLeaves10A.lean, R969SignedLeaves10B.lean; merged only to cut poller submissions. No callback discharged by this file alone. -/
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
/-- Branch z = 10 mod 16 signed leaves part A (50 leaves). -/
def leaves10A : List (Nat × Nat × List Int) := [
    (10, 4096, [-655, -651, -853, 131, 1114, 868, 480, 488, -619, 465, -448, 476, -545]),
    (2058, 4096, [92, -996, 813, -812, -565, 481, 498, 465, -448, 476, -545]),
    (1034, 8192, [-655, -651, -853, 465, -448, -545]),
    (5130, 8192, [-655, -651, -853, 131, 1114, 868, 480, 488, -619, 465, -448, -545]),
    (3082, 16384, [92, -996, 813, -812, 506, -509]),
    (11274, 16384, [-655, -651, -853, 465, -448, -545]),
    (7178, 16384, [480, 488, -619, 346, -221, 506, -509]),
    (15370, 16384, [-655, -651, -853, 1005, -1077, 131, 1114, 868, 480, 488, -619, 465, -448, -545]),
    (522, 1024, [-655, -651, -853, 1016, -256, 868, 480, 488, -619, 465, -448, 476, -545]),
    (266, 512, [-655, -651, -619, 606, -658, -783, 354, 356, 465, -448, 476, -545]),
    (138, 2048, [-655, -651, -619, -642, 506, -509]),
    (1162, 2048, [-655, -651, -853, 1016, -256, 868, -784, -788, -619, 465, -448, -545]),
    (650, 2048, [480, 488, -619, 606, -658, 773, 774, 767, 768, 506, -509]),
    (1674, 2048, [638]),
    (394, 1024, [-655, -651, -619, 606, -658, 773, 774, 767, 768, 354, 356, 465, -448, 476, -545]),
    (906, 8192, [92, 1139, 506, -509]),
    (5002, 8192, [560, -346, 465, -448, 476, -545]),
    (2954, 16384, [-655, -651, -853, -784, -788, -619, 465, -448, 476, 506, -509]),
    (11146, 32768, [92, -996, 748, -545]),
    (27530, 65536, [92, -818, 506, -509]),
    (60298, 65536, [92, -986]),
    (7050, 8192, [459, -443, 1097, -887, -953, 1022, 483]),
    (1930, 8192, [1076, -1004, 465, -448, 476, -545]),
    (6026, 65536, [-655, -651, -870, -619, -498, -481, 506, -509]),
    (38794, 131072, [-655, -651, -853, 525, -523, 445, -461, -852, -973, -904]),
    (104330, 262144, [-655, -651, -853, 562, 480, 488, 506, -509]),
    (235402, 262144, [459, -443, 562, 480, 488, 506, -509]),
    (22410, 32768, [939, -619, 465, -448, 476, -545]),
    (14218, 16384, [459, -443, 592, 587, 562, 480, 488, -619, 465, -448, 476, -545]),
    (3978, 4096, [-655, -651, -853, -784, -788, -619, 465, -448, 476, -545]),
    (74, 128, []),
    (42, 2048, [459, -443]),
    (1066, 2048, []),
    (554, 1024, [92, -565, 481, 498, 606, -658, 506, -509]),
    (298, 1024, []),
    (810, 1024, [459, -443]),
    (170, 512, []),
    (426, 512, [459, -443]),
    (106, 256, [459, -443]),
    (234, 256, []),
    (26, 64, []),
    (58, 512, [92, 1139, 506, -509]),
    (314, 1024, [-655, -651, 506, -509]),
    (826, 2048, [-655, -651, -488, -480, 506, -509]),
    (1850, 16384, [-655, -651, -488, -480, 124, -826, -221, -727, -551]),
    (10042, 16384, [-655, -651, -488, -480, -311, -1137, -965, 1025, 1035, -986]),
    (5946, 8192, [-655, -651, -488, -480, 564, 506, -509]),
    (3898, 8192, [-655, -651, -488, -480, 606, -658, 773, 774, 767, 768, 448, -465, 506, -509]),
    (7994, 8192, [92, -1047, -1121]),
    (186, 8192, [92, 812, -813, 893, -777, 305, -888, -285, 476, -545])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves10A_shape :
    (leaves10A.all fun leaf =>
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1168)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves10A_check :
    (leaves10A.all (leafCheck helpers)) = true := by
  have hfast : (leaves10A.all leafCheckFast) = true := by decide +kernel
  rw [List.all_eq_true] at hfast ⊢
  intro leaf hleaf
  have hs := List.all_eq_true.mp leaves10A_shape leaf hleaf
  have hshape : ∀ j ∈ leaf.2.2, 1 ≤ j.natAbs ∧ j.natAbs ≤ 1168 := by
    intro j hj
    have hj' := List.all_eq_true.mp hs j hj
    simpa using hj'
  rw [← leafCheckFast_eq hshape]
  exact hfast leaf hleaf

#print axioms leaves10A_check

-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 pattern lean-07341076766a / lean-4ca348f94da8).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone.
-- Efficiency: leafCheckFast (balanced helper-index tree, proved
-- equal to leafCheck helpers under the shape bounds below).


set_option maxHeartbeats 2000000 in
/-- Branch z = 10 mod 16 signed leaves part B (34 leaves). -/
def leaves10B : List (Nat × Nat × List Int) := [
    (4282, 16384, [-655, -651, -488, -480, -960, -878, 506, -509]),
    (12474, 16384, [-639, 1063, -878, 506, -509]),
    (2234, 4096, [-638, -784, -788, 1069, 1159, 902, 887, -1097, 1022, 483]),
    (1210, 2048, [92, 1139, 506, -509]),
    (698, 4096, []),
    (2746, 8192, [1006, 823, 794]),
    (6842, 8192, [-655, -651, -853, -1073, -998, 1103, -525, 448, -465, 506, -509]),
    (1722, 4096, [-655, -651, -853, -1114, -564, -489, 685, 795, -639, 448, -465, 506, -509]),
    (3770, 16384, [-655, -651, -853, -1114, 1022, 483]),
    (11962, 16384, [-655, -651, 637, -843]),
    (7866, 8192, []),
    (442, 2048, [459, -443, 627, -1114, -131, 606, -658, 773, 774, 767, 768, 448, -465, 506, -509]),
    (1466, 4096, [-784, -788, 606, -658, 773, 774, 767, 768, 448, -465, 506, -509]),
    (3514, 16384, [-655, -651, -853, -489, 685, 795, -639, 448, -465, 506, -509]),
    (11706, 16384, [459, -443, -562, -639, 448, -465, 506, -509]),
    (7610, 8192, [92, 565, 506, -509]),
    (954, 1024, [92, 1139, 506, -509]),
    (122, 512, [-655, -651, -619, 767, 768, 354, 356, -402, -260, 476, -545]),
    (378, 1024, [-655, -651, -853, 506, -509]),
    (890, 1024, [-838]),
    (250, 512, [-838]),
    (506, 32768, [459, -443, -491, -471, -477, 825, 828, -579]),
    (16890, 32768, [-655, -651, -853, 885, -1096, 896, 1034, 868, -221, 476, -545]),
    (8698, 65536, [560, -346, -402, -260, 476, -545]),
    (41466, 65536, [560, -346, 311, 506, -509]),
    (25082, 32768, []),
    (4602, 8192, [92, 1139, 506, -509]),
    (2554, 4096, [-655, -651, -488, -480, 606, -658, 773, 774, 506, -509]),
    (1530, 4096, [-335, 911, -974, 638, 724, 461, -445, 363, -95, 506, -509]),
    (3578, 8192, [459, -443, 638, 724, 461, -445, 363, -95, 506, -509]),
    (7674, 8192, [-655, -651, -488, -480, 606, -658, 354, 356, -402, -260, 221, 506, -509]),
    (1018, 2048, [-655, -651, -488, -480, 606, -658, 773, 774, 506, -509]),
    (2042, 4096, [-655, -651, -619, 849, -862, 569, 476, -545]),
    (4090, 4096, [-655, -651, -853, 445, -461, -724, -638, -838])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves10B_shape :
    (leaves10B.all fun leaf =>
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1168)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves10B_check :
    (leaves10B.all (leafCheck helpers)) = true := by
  have hfast : (leaves10B.all leafCheckFast) = true := by decide +kernel
  rw [List.all_eq_true] at hfast ⊢
  intro leaf hleaf
  have hs := List.all_eq_true.mp leaves10B_shape leaf hleaf
  have hshape : ∀ j ∈ leaf.2.2, 1 ≤ j.natAbs ∧ j.natAbs ≤ 1168 := by
    intro j hj
    have hj' := List.all_eq_true.mp hs j hj
    simpa using hj'
  rw [← leafCheckFast_eq hshape]
  exact hfast leaf hleaf

#print axioms leaves10B_check

end R969Forest
