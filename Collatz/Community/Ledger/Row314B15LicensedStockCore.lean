import Collatz.Community.Ledger.Row314B15LicensedParent
import Collatz.Community.Ledger.Row314B15PrimitiveCut

namespace CollatzConjecture.Row314B15LicensedStockCore
open Row314B15PrimitiveCut (Good)
open Row314B15LicensedParent (n source lower18 lower19 buyer)
open Row314CriticalOriginal (old L)
open Row314CommonRank (Below)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open ThreeLowPairRank (Q)

/-- The complete finite item needed for unconditional prices in the raw book. -/
theorem terminal_excluded (checked : Good 0 4865) (a h : ℕ) :
    ¬Row314CostedPointed.terminal h (buyer a) := by
  rintro ⟨z,_,used,_⟩
  apply Row314B15PrimitiveCut.no_used checked used (89+48*a)
  change 182295228178+97844723712*a=874802962+2038431744*(89+48*a)
  omega

theorem original_stock (checked : Good 0 4865) (a : ℕ) (licensed : CheapSix (source a)) :
    old (buyer a) = L*buyer a := by
  apply Row314CriticalOriginal.at_shield (b:=buyer a) (by dsimp [buyer]; omega)
    (Row314B15LicensedParent.shield20_of_cheap a licensed)
  rintro ⟨_,h,_,_,_,term,_⟩
  exact terminal_excluded checked a h term

/-- Original Below buys both sibling comparisons, uniformly in every licence and label. -/
theorem purchased (checked : Good 0 4865) {P : ℕ → Prop} (a : ℕ)
    (licensed : CheapSix (source a)) (below : Below old P (buyer a)) :
    Q P (lower18 a) ∧ Q P (lower19 a) :=
  Row314B15LicensedParent.grants_of_licensed_stock a licensed
    (original_stock checked a licensed) below

/-- On valuation one the original six-parent is an actual registered physical ticket. -/
theorem valuation_one (checked : Good 0 4865) {P : ℕ → Prop} (t : ℕ)
    (below : Below Row314CrossedFloorBatchCriterion.weight P
      (182295228178+97844723712*(9270+32768*t))) :
    Q P (3375837586+1811939328*(9270+32768*t)) ∧
    Q P (40510050706+21743271936*(9270+32768*t)) := by
  have e : n (1+4*t)=9270+32768*t := by dsimp [n]; omega
  change Below old P (buyer (9270+32768*t)) at below
  change Q P (lower18 (9270+32768*t)) ∧ Q P (lower19 (9270+32768*t))
  rw [←e] at below ⊢
  exact purchased checked _ (Row314B15LicensedParent.cheap (1+4*t)) below

#print axioms terminal_excluded
#print axioms original_stock
#print axioms valuation_one
end CollatzConjecture.Row314B15LicensedStockCore
