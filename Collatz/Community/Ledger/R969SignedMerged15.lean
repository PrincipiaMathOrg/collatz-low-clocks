/- R969 merged signed leaves. Identical declarations/statements to R969SignedLeaves15A.lean; merged only to cut poller submissions. No callback discharged by this file alone. -/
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
/-- Branch z = 15 mod 16 signed leaves part A (46 leaves). -/
def leaves15A : List (Nat × Nat × List Int) := [
    (15, 256, [-655, -651, -853]),
    (143, 4096, [92, -273]),
    (2191, 4096, [745, -754]),
    (1167, 2048, [1076, -1004, 921, 260, 402, -545]),
    (655, 1024, [745, -754, -825, 459, -443, -483, -1022]),
    (399, 2048, [-655, -651, -853, -784, -788, 465, -448, 548, -476, -1062, -921, 707, 505, -509]),
    (1423, 2048, [92, -818, -639, -1003, -876, -545]),
    (911, 1024, [-655, -651, -853, -784, -788, 465, -448, -545]),
    (79, 256, [1076, -1004, 1099, -894, -991, 505, -509]),
    (207, 512, [-655, -651, -853]),
    (463, 4096, [-655, -651, -853, 662, 767, 768, -545]),
    (2511, 8192, [1076, -1004, 1099, -894, 505, -509]),
    (6607, 8192, [92, -565, 481, 498, 707, 279, -545]),
    (1487, 2048, [939, 957, 767, 768, -356, -354, 890, -648, -545]),
    (975, 2048, [92, -565, 481, 498, 767, 768, -571]),
    (1999, 4096, [745, -754, -639, -1003, -876, -402, -260, 1149, 221, -545]),
    (4047, 4096, [817, -402, -260, 1149, 221, -545]),
    (47, 64, [-655, -651, -853, -639, -1003, 224, -774, -773, -402, -260, -545]),
    (31, 256, [1076, -1004, 921, -545]),
    (159, 512, [92, -818, 921, -545]),
    (415, 1024, [-655, -651, 789, 779, -545]),
    (927, 4096, [92, -545]),
    (2975, 4096, [817, 990, -1019, 921, -545]),
    (1951, 2048, [-655, -651, 603, -605, 789, 779, -545]),
    (95, 1024, [1076, -1004, 921, -545]),
    (607, 2048, [92, 705, 481, 498, 767, 768, 642, 465, -448, -402, -260, -545]),
    (1631, 2048, [817, 1144, 921, -545]),
    (351, 1024, [817, 1144, 767, 768, 642, 465, -448, 789, 779, -545]),
    (863, 8192, [560, -561, 465, -448, -402, -260, 285, -571]),
    (4959, 8192, [92, 812, -813, 748, -538, 1139, -545]),
    (2911, 8192, [92, 812, -813, -1146, 465, -448, 789, 779, -545]),
    (7007, 8192, [92, -849, 767, 768, -772, 663, 465, -448, 649, -633, -545]),
    (1887, 2048, [92, 812, -813, 748, 705, 481, 498, 921, -545]),
    (223, 2048, [92, -496, 311, 921, -545]),
    (1247, 16384, [745, -754, -402, -260, -545]),
    (9439, 16384, [745, -754, -825, -1046, -1120, 461, -445, 574, -578, -787, -402, -260, -545]),
    (5343, 8192, [817, 921, -545]),
    (3295, 8192, [92, 812, -813, 705, 481, 498, 921, -545]),
    (7391, 8192, [817, 489, -402, -260, -545]),
    (735, 8192, [92, -496, 311, 921, 260, 402, 443, -459]),
    (4831, 8192, [92, 812, -813, 871, -774, -773, 826, 511, -257, 443, -459]),
    (2783, 4096, [92, -1035, 1081, -986]),
    (1759, 4096, [92, 812, -813, 228, -509]),
    (3807, 4096, [92, 640, -520, -545]),
    (479, 512, [1076, -1004, 921, -545]),
    (63, 64, [-655, -651, -853])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves15A_shape :
    (leaves15A.all fun leaf =>
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1168)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves15A_check :
    (leaves15A.all (leafCheck helpers)) = true := by
  have hfast : (leaves15A.all leafCheckFast) = true := by decide +kernel
  rw [List.all_eq_true] at hfast ⊢
  intro leaf hleaf
  have hs := List.all_eq_true.mp leaves15A_shape leaf hleaf
  have hshape : ∀ j ∈ leaf.2.2, 1 ≤ j.natAbs ∧ j.natAbs ≤ 1168 := by
    intro j hj
    have hj' := List.all_eq_true.mp hs j hj
    simpa using hj'
  rw [← leafCheckFast_eq hshape]
  exact hfast leaf hleaf

#print axioms leaves15A_check

end R969Forest
