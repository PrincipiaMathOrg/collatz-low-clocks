import Collatz.Community.Ledger.Row314JointPrice
import Collatz.Community.Ledger.Row314CompFiveHigh

namespace CollatzConjecture.Row314JointPrice
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)

set_option exponentiation.threshold 2048
set_option maxRecDepth 40000

/-- Outside the donor progressions kept by the older books, every companion-five caller has sufficient price. -/
theorem compFive_off_keep {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ} (family : h%8=7)
    (off : ¬Keep E (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (weight E G L) P (82+288*h)) : Q P (82+288*h) := by
  apply Row314CompFiveHigh.compFive_paid (tariff E G) inv family live _ below
  classical
  by_cases raised : Row314OwnThreeFourFive.Raised (82+288*h)
  · rw [at_protected G raised,Row314FootRank.price,if_pos raised]
    have pos : 0<Row314CompSixRank.price (82+288*h) := by
      unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
      split_ifs <;> decide
    exact (by decide : baseCharge*Row314CompFiveHigh.unit≤Row314FootRank.high).trans
      (Nat.le_mul_of_pos_right _ pos)
  · change highCharge ≤ price E G (82+288*h)
    rw [at_high G (by omega) raised off]

#print axioms compFive_off_keep
end CollatzConjecture.Row314JointPrice
