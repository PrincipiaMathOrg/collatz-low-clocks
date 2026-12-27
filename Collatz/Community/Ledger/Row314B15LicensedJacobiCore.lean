import Collatz.Community.Ledger.Row314B15LicensedStockCore
import Collatz.Community.Ledger.Row314B15ChargeSix

namespace CollatzConjecture.Row314B15LicensedJacobiCore
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open Row314B15ChargeSix (d18 d19 physical)
open ThreeLowPairRank (Q)

/-- The complete affine leaf paid by the two original licensed sibling gates. -/
theorem physical_leaf (checked : Row314B15PrimitiveCut.Good 0 4865) {P : ℕ → Prop} (j : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (physical j)) : Q P (physical j) := by
  let a := 9270+32768*(6+32*j)
  have hb : Row314B15LicensedParent.buyer a=physical j := by
    dsimp [a,Row314B15LicensedParent.buyer,physical]; omega
  have h18 : Row314B15LicensedParent.lower18 a=d18 j := by
    dsimp [a,Row314B15LicensedParent.lower18,d18]; omega
  have h19 : Row314B15LicensedParent.lower19 a=d19 j := by
    dsimp [a,Row314B15LicensedParent.lower19,d19]; omega
  have wallet : Below old P (Row314B15LicensedParent.buyer a) := hb.symm ▸ below
  obtain ⟨left,right⟩ := Row314B15LicensedStockCore.valuation_one checked (6+32*j) wallet
  change Q P (Row314B15LicensedParent.lower18 a) at left
  change Q P (Row314B15LicensedParent.lower19 a) at right
  rw [h18] at left
  rw [h19] at right
  exact Row314B15ChargeSix.original_of_grants j inv left right

/-- This actual original-degree charge reading licenses the entire two-donor leaf. -/
theorem selected_original (checked : Row314B15PrimitiveCut.Good 0 4865) {P : ℕ → Prop} (t : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314CrossedFloorBatchCriterion.weight P (Row314B15ChargeCover.buyer t))
    (charge : Row314B15ChargeCover.reading 5 6 (Row314B15ChargeCover.buyer t)) :
    Q P (Row314B15ChargeCover.buyer t) := by
  obtain ⟨j,_,degree⟩ := Row314B15ChargeSix.selected t charge
  rw [degree] at below ⊢
  exact physical_leaf checked j inv below

#print axioms physical_leaf
#print axioms selected_original
end CollatzConjecture.Row314B15LicensedJacobiCore
