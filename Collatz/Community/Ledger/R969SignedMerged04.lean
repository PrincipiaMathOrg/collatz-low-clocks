/- R969 merged signed leaves. Identical declarations/statements to R969SignedLeaves04A.lean; merged only to cut poller submissions. No callback discharged by this file alone. -/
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
/-- Branch z = 4 mod 16 signed leaves part A (23 leaves). -/
def leaves04A : List (Nat × Nat × List Int) := [
    (4, 1024, [-655, -651, 603, -605, 892, -1098, -774, -773, -772, 811, 826, 789, 779, 506, -509]),
    (516, 1024, [92, -822, 1084, 789, 779, -571]),
    (260, 512, [-655, -651, 603, -605, 707, 506, -509]),
    (132, 256, [92, 538, -818, 506, -509]),
    (68, 128, [92, -569, 640, -571]),
    (36, 256, [92, 465, -448, 789, 779, -571]),
    (164, 512, [1076, -1004, 978, -864, 703, 465, -448, 476, -545]),
    (420, 512, [1076, -1004, 1099, -894, -920, -501, -571]),
    (100, 512, []),
    (356, 2048, [92, 205, 569, -571]),
    (1380, 4096, [-655, -651, 788, 784, 1099, -894, 506, -509]),
    (3428, 8192, [92, -488, -480, 744, 753, 789, 779, -571]),
    (7524, 8192, [92, 789, 779, -571]),
    (868, 4096, [92, 682, 1129, -903, -993, -1157, -1165, -688, 707, 506, -509]),
    (2916, 4096, [92, -922, 279, -571]),
    (1892, 8192, [92, 658, -811, 1150, 648, 826, -221, -501, -571]),
    (5988, 8192, [92, -703, -1038, -559, 1003, 1075, -221, -501, -571]),
    (3940, 4096, [92, -703, -221, -569, 640, -571]),
    (228, 512, [560, 639, 849, -920, 634, 1166, -571]),
    (484, 1024, []),
    (996, 2048, [560, -1075, -1003, 124, 826, 789, 779, -571]),
    (2020, 2048, [92, 448, -465, -703, -728, 548, -571]),
    (20, 32, [459, -443])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves04A_shape :
    (leaves04A.all fun leaf =>
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1168)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves04A_check :
    (leaves04A.all (leafCheck helpers)) = true := by
  have hfast : (leaves04A.all leafCheckFast) = true := by decide +kernel
  rw [List.all_eq_true] at hfast ⊢
  intro leaf hleaf
  have hs := List.all_eq_true.mp leaves04A_shape leaf hleaf
  have hshape : ∀ j ∈ leaf.2.2, 1 ≤ j.natAbs ∧ j.natAbs ≤ 1168 := by
    intro j hj
    have hj' := List.all_eq_true.mp hs j hj
    simpa using hj'
  rw [← leafCheckFast_eq hshape]
  exact hfast leaf hleaf

#print axioms leaves04A_check

end R969Forest
