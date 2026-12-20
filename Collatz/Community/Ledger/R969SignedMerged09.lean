/- R969 merged signed leaves. Identical declarations/statements to R969SignedLeaves09A.lean, R969SignedLeaves09B.lean; merged only to cut poller submissions. No callback discharged by this file alone. -/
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
/-- Branch z = 9 mod 16 signed leaves part A (50 leaves). -/
def leaves09A : List (Nat × Nat × List Int) := [
    (9, 1024, [-655, -651, 603, -605, 480, 488, 788, 784]),
    (521, 2048, [-655, -651, -488, -480, 788, 784]),
    (1545, 4096, [-655, -651, -853, -228, 705, 481, 498, 465, -448, 260, -571]),
    (3593, 4096, [-655, -651, -853]),
    (265, 1024, [92, 705, 481, 498, 465, -448, 260, 727, 221, 385, -571]),
    (777, 4096, [-655, -651, -853, 744, 753, 521, 34, 460, -444, -804, 998, 1073, 1009, 1112, -768, -767, 788, 784]),
    (2825, 4096, [-655, -651, -853, 970, 1042, -356, -354, 260, 476, -545]),
    (1801, 2048, [-655, -651, 603, -605, 480, 488, 788, 784]),
    (137, 512, [92, 705, 481, 498, 465, -448, -922, -378, -571]),
    (393, 512, [-655, -651, 603, -605, 480, 488, 788, 784]),
    (73, 512, [-655, -651, -853, 465, -448, 506, -509]),
    (329, 4096, [92, 279, -476, 225, 448, -465]),
    (2377, 4096, [-655, -651, 605, -603, 788, 784]),
    (1353, 2048, [92, 894, -1099, -498, -481, -705, 506, -509]),
    (841, 8192, [745, -754, -1145, 971, -899, 825, -1011, -483, -1022, 491]),
    (4937, 8192, [-655, -651, -853, -562, 459, -443, 465, -448, -225, 476, -545]),
    (2889, 4096, [-655, -651, 506, -509]),
    (1865, 8192, [92, 634, 1166, 448, -465, -498, -481, 565, 506, -509]),
    (5961, 16384, [92, -279, -285, -225, 476, -545]),
    (14153, 16384, [453, -948, -498, -481, 565, 506, -509]),
    (3913, 4096, [92, 894, -1099]),
    (201, 256, [92, 705, 481, 498, 678, 279, -571]),
    (41, 1024, [92, 224, 767, 768, 850, -571]),
    (553, 1024, [459, -443, -491, -471, -477, 1022, 483]),
    (297, 512, [92, 850, -571]),
    (169, 256, [-655, -651, -853]),
    (105, 512, [-655, -651, 767, 768, 850, -571]),
    (361, 1024, [92, 844, 506, -509]),
    (873, 2048, [-655, -651, -853]),
    (1897, 2048, [92, 850, -571]),
    (233, 512, [-655, -651, -853]),
    (489, 1024, [-655, -651, 767, 768, -313, -772, -1084, -1116, 915, -951, 448, -465, -498, -481, -705, 115, 228, 850, -571]),
    (1001, 2048, [92, 705, 481, 498, 707, 279, -571]),
    (2025, 4096, [92, -844, 260, -545]),
    (4073, 4096, [1076, -1004, 767, 768, -313, -772, 257, -545]),
    (25, 256, [-655, -651, -853, 465, -448, 934, -571]),
    (153, 256, [92, 506, -509]),
    (89, 512, [92, 506, -509]),
    (345, 512, [92, 481, 498, 765, -748, 506, -509]),
    (217, 512, [-655, -651, 788, 784]),
    (473, 512, [1076, -1004, -498, -481, -986]),
    (57, 256, [-655, -651, -853, 465, -448, 934, -571]),
    (185, 512, [939, 788, 784]),
    (441, 4096, [939, 605, -603, 767, 768, -356, -354, 506, -509]),
    (2489, 16384, [939, 906, 465, -448, 257, -571]),
    (10681, 16384, [697, -613]),
    (6585, 32768, [939, 906, 465, -448, 260, -551]),
    (22969, 32768, [-655, -651, -853, 970, 1042, 1148, 906, 465, -448, 260, -551]),
    (14777, 32768, [92, 578, -574, 1055, 793, -630]),
    (31161, 32768, [92, 445, -461, 697, -613])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves09A_shape :
    (leaves09A.all fun leaf =>
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1168)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves09A_check :
    (leaves09A.all (leafCheck helpers)) = true := by
  have hfast : (leaves09A.all leafCheckFast) = true := by decide +kernel
  rw [List.all_eq_true] at hfast ⊢
  intro leaf hleaf
  have hs := List.all_eq_true.mp leaves09A_shape leaf hleaf
  have hshape : ∀ j ∈ leaf.2.2, 1 ≤ j.natAbs ∧ j.natAbs ≤ 1168 := by
    intro j hj
    have hj' := List.all_eq_true.mp hs j hj
    simpa using hj'
  rw [← leafCheckFast_eq hshape]
  exact hfast leaf hleaf

#print axioms leaves09A_check

-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 pattern lean-07341076766a / lean-4ca348f94da8).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone.
-- Efficiency: leafCheckFast (balanced helper-index tree, proved
-- equal to leafCheck helpers under the shape bounds below).


set_option maxHeartbeats 2000000 in
/-- Branch z = 9 mod 16 signed leaves part B (6 leaves). -/
def leaves09B : List (Nat × Nat × List Int) := [
    (1465, 16384, [375]),
    (9657, 16384, [92, 465, -448, 257, -571]),
    (5561, 8192, [-655, -651, -853, -564, -795, -685, 788, 784]),
    (3513, 4096, [697, -613]),
    (953, 1024, [92, 788, 784]),
    (121, 128, [92, 506, -509])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves09B_shape :
    (leaves09B.all fun leaf =>
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1168)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves09B_check :
    (leaves09B.all (leafCheck helpers)) = true := by
  have hfast : (leaves09B.all leafCheckFast) = true := by decide +kernel
  rw [List.all_eq_true] at hfast ⊢
  intro leaf hleaf
  have hs := List.all_eq_true.mp leaves09B_shape leaf hleaf
  have hshape : ∀ j ∈ leaf.2.2, 1 ≤ j.natAbs ∧ j.natAbs ≤ 1168 := by
    intro j hj
    have hj' := List.all_eq_true.mp hs j hj
    simpa using hj'
  rw [← leafCheckFast_eq hshape]
  exact hfast leaf hleaf

#print axioms leaves09B_check

end R969Forest
