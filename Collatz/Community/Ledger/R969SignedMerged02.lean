/- R969 merged signed leaves. Identical declarations/statements to R969SignedLeaves02A.lean; merged only to cut poller submissions. No callback discharged by this file alone. -/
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
/-- Branch z = 2 mod 16 signed leaves part A (43 leaves). -/
def leaves02A : List (Nat × Nat × List Int) := [
    (2, 512, [-655, -651, -853, -401, -631, 646, -989, 465, -448, 476, -545]),
    (258, 1024, [-655, -651, -853, -642, 354, 356, 465, -448, 476, -545]),
    (770, 2048, []),
    (1794, 8192, [92, 1098, -892, 921, 448, -465, -221, 506, -509]),
    (5890, 16384, [612, 736, 750]),
    (14082, 16384, [459, -443, -491, -471, -477, 599, 496, 565, -221, 506, -509]),
    (3842, 4096, [92, -221, 506, -509]),
    (130, 1024, [92, 565, 465, -448, 476, -545]),
    (642, 2048, [92, -920, 894, -1099, 921, 476, -545]),
    (1666, 4096, [-655, -651, -853, -784, -788, 921, 476, -545]),
    (3714, 4096, [92, 894, -1099, 465, -448, 476, -545]),
    (386, 2048, [92, 565, 646, -989, 465, -448, 476, -545]),
    (1410, 16384, [560, 639, -784, -788, 565, -558, -476, 448, -465, -221, 505, -509]),
    (9602, 16384, [459, -443, 754, -745]),
    (5506, 16384, [459, -443, -562, 690, 693, 762, 759, 754, -745]),
    (13698, 16384, [92, -260, 476, -545]),
    (3458, 4096, [560, -221, 505, -509]),
    (898, 1024, [-655, -651, -853, -784, -788, 646, -989, 465, -448, 476, -545]),
    (66, 1024, [-655, -651, -853, -639, 346, 989, -646, 892, -1098, 658, -606, -558, -1062, 505, -509]),
    (578, 4096, [92, -541, -818, 506, -509]),
    (2626, 4096, [92, -897, 989, -646, 892, -1098, -565, -986]),
    (1602, 2048, [-655, -651, 603, -605, 480, 488, -619, 465, -448, -951, -511, 506, -509]),
    (322, 4096, [-655, -651, -928, -619, 1099, -894, 506, -509]),
    (2370, 8192, [-655, -651, 603, -605, -619, 788, 784, -639, 346, 989, -646, 1099, -894, 506, -509]),
    (6466, 8192, [-655, -651, -853, -784, -788, 619, 605, -603, 646, -989, 960, 465, -448, -572, -221, 506, -509]),
    (1346, 2048, [-655, -651, -853, -784, -788, -1126, -654, 506, -509]),
    (834, 2048, [-655, -651, -853, -639, 346, 989, -646, 619, 606, -658, -654, -221, 506, -509]),
    (1858, 2048, [-655, -651, -853, -784, -788, 619, 606, -658, -654, -221, 506, -509]),
    (194, 1024, [1076, -1004, 606, -658, 465, -448, -640, -378, -571]),
    (706, 2048, [92, -986]),
    (1730, 4096, [92, 996, -818, 506, -509]),
    (3778, 4096, [-655, -651, -853, -795, -685, 606, -658, 506, -509]),
    (450, 2048, [-655, -651, -853, -784, -788, 465, -448, 221, 506, -509]),
    (1474, 2048, [-655, -651, 788, 784, -795, -685, 523, -525, -986]),
    (962, 2048, [1076, -1004, 606, -658, -703, 506, -509]),
    (1986, 4096, [-655, -651, -853, -639, 506, -509]),
    (4034, 4096, [-655, -651, -853, -639, -224, 737, -889, -131, 523, -525, -986]),
    (34, 256, [1076, -1004, 789, 779, 506, -509]),
    (162, 512, [92, -538, 519, -221, 1062, 558, 789, 779, -551]),
    (418, 512, [742, -346, 639, -795, -685, 789, 779, -551]),
    (98, 256, [638]),
    (226, 256, [-655, -651, -853, -795, -685, 789, 779, -551]),
    (18, 32, [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves02A_shape :
    (leaves02A.all fun leaf =>
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1168)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves02A_check :
    (leaves02A.all (leafCheck helpers)) = true := by
  have hfast : (leaves02A.all leafCheckFast) = true := by decide +kernel
  rw [List.all_eq_true] at hfast ⊢
  intro leaf hleaf
  have hs := List.all_eq_true.mp leaves02A_shape leaf hleaf
  have hshape : ∀ j ∈ leaf.2.2, 1 ≤ j.natAbs ∧ j.natAbs ≤ 1168 := by
    intro j hj
    have hj' := List.all_eq_true.mp hs j hj
    simpa using hj'
  rw [← leafCheckFast_eq hshape]
  exact hfast leaf hleaf

#print axioms leaves02A_check

end R969Forest
