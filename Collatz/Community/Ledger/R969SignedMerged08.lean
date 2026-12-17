/- R969 merged signed leaves. Identical declarations/statements to R969SignedLeaves08A.lean; merged only to cut poller submissions. No callback discharged by this file alone. -/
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
/-- Branch z = 8 mod 16 signed leaves part A (17 leaves). -/
def leaves08A : List (Nat × Nat × List Int) := [
    (8, 64, []),
    (40, 512, [92, 476, -545]),
    (296, 1024, [92, 548, -687, 476, -545]),
    (808, 1024, [92, -565, 1130, -821, -986]),
    (168, 1024, [92, -565, 802, -986]),
    (680, 1024, [92, 1168, 481, 498, 1099, -894, 506, -509]),
    (424, 512, [92, 548, -545]),
    (104, 256, [92, 1168, 481, 498, 707, 506, -509]),
    (232, 512, [92, 894, -1099, 707, 506, -509]),
    (488, 2048, [459, -443, 825, 707, 506, -509]),
    (1512, 16384, [92, 892, -1098, 448, -465, 1079, 826, 506, -509]),
    (9704, 16384, [92, -703, -864, -810, -978, 707, 506, -509]),
    (5608, 16384, [92, -663, 826, -221, 476, -545]),
    (13800, 16384, [92, -663, 773, 774, -224, 1079, 826, -221, 476, -545]),
    (3560, 4096, [92, -565, -986]),
    (1000, 1024, [92, 687, -548, -221, 476, -545]),
    (24, 32, [92, 1139, 506, -509])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves08A_shape :
    (leaves08A.all fun leaf =>
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1168)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves08A_check :
    (leaves08A.all (leafCheck helpers)) = true := by
  have hfast : (leaves08A.all leafCheckFast) = true := by decide +kernel
  rw [List.all_eq_true] at hfast ⊢
  intro leaf hleaf
  have hs := List.all_eq_true.mp leaves08A_shape leaf hleaf
  have hshape : ∀ j ∈ leaf.2.2, 1 ≤ j.natAbs ∧ j.natAbs ≤ 1168 := by
    intro j hj
    have hj' := List.all_eq_true.mp hs j hj
    simpa using hj'
  rw [← leafCheckFast_eq hshape]
  exact hfast leaf hleaf

#print axioms leaves08A_check

end R969Forest
