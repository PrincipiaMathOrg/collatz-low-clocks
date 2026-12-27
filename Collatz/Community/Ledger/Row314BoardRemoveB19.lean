import Collatz.Community.Ledger.Row314JointPhysicalCharges

namespace CollatzConjecture.Row314BoardRemoveB19

open Row314CommonRank (parent)
open Row314JointPhysicalCharges (chargeRadius modulus degree_selects MarkedRows SmallSource SparsePrior)
open Row314NestedSiblingRule (Mark)
open Row314BoardOriginalRemaining (Required)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

def MarkedRows17 : Prop := ∀ i : Fin 19, i.val≠15 → i.val≠18 → ∀ u,
  HeightOneSparseJacobiOriginal.Accepts (parent (2*u)) (chargeRadius i) (modulus i) →
  Mark Extra (parent (2*u)) → SmallSource (parent (2*u)) →
  SparsePrior (parent (2*u)) → Required ReachesOne u

/-- Plugging the whole B19 mark exclusion into its original Jacobi coordinate. -/
theorem restore
    (excluded : ∀ {u : ℕ}, u%524288=93347 →
      Mark Extra (82+576*u) → SparsePrior (82+576*u) → False)
    (remaining : MarkedRows17) : MarkedRows := by
  intro i live u seen mark source prior
  by_cases isB19 : i.val=18
  · have index : i=(18 : Fin 19) := Fin.ext isB19
    subst i
    have member := (degree_selects 18 u).mp seen
    have actual : u%524288=93347 := by exact member
    have price : parent (2*u)=82+576*u := by unfold parent; omega
    rw [price] at mark prior
    exact (excluded actual mark prior).elim
  · exact remaining i live isB19 u seen mark source prior

#print axioms restore
end CollatzConjecture.Row314BoardRemoveB19
