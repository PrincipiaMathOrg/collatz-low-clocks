-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 pattern lean-07341076766a / lean-4ca348f94da8).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone.
-- Efficiency: leafCheckFast (balanced helper-index tree, proved
-- equal to leafCheck helpers under the shape bounds below).
import Collatz.Community.Ledger.R969HelperIndex

namespace R969Forest

set_option maxHeartbeats 2000000 in
/-- Branch z = 0 mod 16 signed leaves part A (1 leaves). -/
def leaves00A : List (Nat × Nat × List Int) := [
    (0, 16, [459, -443])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves00A_shape :
    (leaves00A.all fun leaf =>
      leaf.2.2.all fun j => decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1168)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves00A_check :
    (leaves00A.all (leafCheck helpers)) = true := by
  have hfast : (leaves00A.all leafCheckFast) = true := by decide +kernel
  rw [List.all_eq_true] at hfast ⊢
  intro leaf hleaf
  have hs := List.all_eq_true.mp leaves00A_shape leaf hleaf
  have hshape : ∀ j ∈ leaf.2.2, 1 ≤ j.natAbs ∧ j.natAbs ≤ 1168 := by
    intro j hj
    have hj' := List.all_eq_true.mp hs j hj
    simpa using hj'
  rw [← leafCheckFast_eq hshape]
  exact hfast leaf hleaf

#print axioms leaves00A_check
end R969Forest
