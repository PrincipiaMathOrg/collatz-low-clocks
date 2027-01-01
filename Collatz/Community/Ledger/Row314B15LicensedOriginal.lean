import Collatz.Community.Ledger.Row314B15PrimitivePages
import Collatz.Community.Ledger.Row314B15LicensedJacobiCore

namespace CollatzConjecture.Row314B15LicensedOriginal
open Row314B15LicensedParent (buyer source lower18 lower19)
open Row314CriticalOriginal (old L)
open Row314CommonRank (Below)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open ThreeLowPairRank (Q)

theorem original_stock (a : ℕ) (licensed : CheapSix (source a)) :
    old (buyer a) = L * buyer a :=
  Row314B15LicensedStockCore.original_stock Row314B15PrimitivePages.complete a licensed

theorem purchased {P : ℕ → Prop} (a : ℕ) (licensed : CheapSix (source a))
    (below : Below old P (buyer a)) : Q P (lower18 a) ∧ Q P (lower19 a) :=
  Row314B15LicensedStockCore.purchased Row314B15PrimitivePages.complete a licensed below

/-- The genuine six-parent ticket gives both original purchases throughout this licence. -/
theorem licence1078 {P : ℕ → Prop} (v : ℕ)
    (below : Below old P (buyer (1078+8192*v))) :
    Q P (lower18 (1078+8192*v)) ∧ Q P (lower19 (1078+8192*v)) :=
  purchased _ (Row314B15LicensedParent.cheap v) below

theorem selected_original {P : ℕ → Prop} (t : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314CrossedFloorBatchCriterion.weight P (Row314B15ChargeCover.buyer t))
    (charge : Row314B15ChargeCover.reading 5 6 (Row314B15ChargeCover.buyer t)) :
    Q P (Row314B15ChargeCover.buyer t) :=
  Row314B15LicensedJacobiCore.selected_original Row314B15PrimitivePages.complete t inv below charge

#print axioms original_stock
#print axioms purchased
#print axioms licence1078
#print axioms selected_original
end CollatzConjecture.Row314B15LicensedOriginal
