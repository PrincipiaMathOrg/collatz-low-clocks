import Collatz.Community.Ledger.Row314Signed613CarryPrice
import Collatz.Community.Ledger.Row314SignedThreeGuards

namespace CollatzConjecture.Row314Signed613Original
open ThreeHeightSixGateCertificates (Gate)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314Signed613PaidCore (face)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem address (j : ℕ) : face j = Row314Signed613Guard.buyer (53515871288+264479053824*j) := by
  unfold face Row314Signed613Guard.buyer
  omega

theorem price (j : ℕ) : old (face j) = Row314CriticalOriginal.L * face j := by
  apply Row314Signed613CarryPrice.price
  rw [address]
  exact Row314Signed613Guard.unmarked _

theorem carry (j : ℕ) {P : ℕ → Prop} (iv : Inv P) (below : Below old P (face j)) :
    Q P (face j) := Row314Signed613Carry.priced j iv (price j) below

theorem original (t : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (below : Below old P (Row314Signed613Guard.buyer t)) : Q P (Row314Signed613Guard.buyer t) :=
  Row314Signed613Guard.of_carry t iv below (fun j hb => carry j iv hb)

#print axioms price
#print axioms carry
#print axioms original
end CollatzConjecture.Row314Signed613Original
