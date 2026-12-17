import Collatz.Community.Ledger.Row314BoardB19Mark
import Collatz.Community.Ledger.Row314BoardB19Physical
import Collatz.Community.Ledger.Row314JointPhysicalCharges

namespace CollatzConjecture.Row314BoardB19Mixed

open Row314BoardB19Mark (buyer)
open Row314NestedSiblingRule (Mark)
open Row314JointPhysicalCharges (SparsePrior interval_of_prior)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- B19's original costly mark cannot coexist with the earlier rooted Sparse comparisons. -/
theorem excluded (j : ℕ) (mark : Mark Extra (buyer j)) (prior : SparsePrior (buyer j)) : False := by
  obtain ⟨h,z,gd,res,phase,_,hs,hb⟩ := Row314BoardB19Mark.required j Extra mark
  exact Row314BoardB19Physical.impossible gd res phase
    (fun _ pos cap => interval_of_prior prior pos cap) z hs hb

/-- The same implication in the dashboard's original coordinate. -/
theorem excluded_at {u : ℕ} (row : u%524288=93347)
    (mark : Mark Extra (82+576*u)) (prior : SparsePrior (82+576*u)) : False := by
  have eqn : 82+576*u = buyer (u/524288) := by
    have div := Nat.mod_add_div u 524288
    unfold buyer
    omega
  rw [eqn] at mark prior
  exact excluded _ mark prior

#print axioms excluded_at
end CollatzConjecture.Row314BoardB19Mixed
