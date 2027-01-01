import Collatz.Community.Ledger.Row314Signed312CarryPrice
import Collatz.Community.Ledger.Row314Signed312Guard

namespace CollatzConjecture.Row314Signed312Original
open ThreeHeightSixGateCertificates (Gate)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314Signed312PaidCore (face)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem address (j : ℕ) : face j = Row314Signed312Guard.buyer (35740158+229582512*j) := by
  unfold face Row314Signed312Guard.buyer
  omega

theorem price (j : ℕ) : old (face j) = Row314CriticalOriginal.L * face j := by
  apply Row314Signed312CarryPrice.price
  rw [address]
  exact Row314Signed312Guard.unmarked _

theorem carry (j : ℕ) {P : ℕ → Prop} (iv : Inv P) (below : Below old P (face j)) :
    Q P (face j) := Row314Signed312Carry.priced j iv (price j) below

theorem original (t : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (below : Below old P (Row314Signed312Guard.buyer t)) : Q P (Row314Signed312Guard.buyer t) :=
  Row314Signed312Guard.of_carry t iv below (fun j hb => carry j iv hb)

#print axioms price
#print axioms carry
#print axioms original
end CollatzConjecture.Row314Signed312Original
