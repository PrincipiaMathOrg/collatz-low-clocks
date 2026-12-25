import Collatz.Community.Ledger.Row314B02SignedShield
import Collatz.Community.Ledger.Row314B02HighUnmarked
import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314B02SignedGuard
open Row314CommonRank (Below parent)
open Row314CriticalTransfer (Active Inv)
open Row314CriticalOriginal (old)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
open private Discounted Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

def buyer (t : ℕ) : ℕ := 207540370 + 603979776*t

theorem unmarked (t : ℕ) : ¬Discounted (buyer t) := by
  have eq : buyer t = 56545426 + 75497472*(2+8*t) := by unfold buyer; omega
  rw [eq]
  exact Row314B02HighUnmarked.no_discount Extra (2+8*t)

/-- Preserve the Shield alternative in the original critical callback, as in
Row314OriginalBuyerSupport.active_support, and apply the exact signed-row exhaustion. -/
theorem active (t : ℕ) (a : Active old (buyer t)) : ∃ j, t=112715866+114791256*j := by
  obtain ⟨h,address,_,cb,_,_⟩ := Row314CriticalOriginal.critical a
  have nd : ¬Discounted (parent h) := by rw [←address]; exact unmarked t
  have held : Shield (parent h) := by
    rcases (cb.resolve_right nd).1.1 with ⟨_,on⟩ | ⟨five,_⟩
    · exact on
    · have one := (Row314CostedPointed.only_height_one cb).1
      change (82+288*h)%576=82 at one
      omega
  rw [←address] at held
  exact Row314B02SignedShield.cofactor t held

/-- The original induction premise only needs the explicitly stated Carry. -/
theorem of_carry (t : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (buyer t))
    (carry : ∀ j, Below old P (68078103705866386+69331597085638656*j) →
      Q P (68078103705866386+69331597085638656*j)) : Q P (buyer t) := by
  classical
  by_contra bad
  have a : Active old (buyer t) := ⟨⟨by unfold buyer; omega,by unfold buyer; omega⟩,P,inv,below,bad⟩
  obtain ⟨j,eq⟩ := active t a
  have b : buyer t=68078103705866386+69331597085638656*j := by unfold buyer; omega
  rw [b] at below bad
  exact bad (carry j below)

#print axioms unmarked
#print axioms active
#print axioms of_carry
end CollatzConjecture.Row314B02SignedGuard
