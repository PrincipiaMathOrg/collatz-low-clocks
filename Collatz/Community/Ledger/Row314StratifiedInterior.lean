import Collatz.Community.Ledger.Row314InteriorTariffPaid
import Collatz.Community.Ledger.Row314StratifiedPrice

namespace CollatzConjecture.Row314StratifiedInterior
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314InteriorTariff (Caller)
open Row314FootRank (Foot low)
open Row314StratifiedPrice (weight price)
open private source from Collatz.Community.Ledger.Row314FootInterior
set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

theorem menu {A X : ℕ → Prop} (G : ℕ → ℕ) (L : ℕ) (included : ∀ b, Row314JointInterior.Donors b → A b) :
    Row314InteriorTariff.Menu (weight A X G L) := by
  constructor
  · intro b c caller liveB liveC _ foot helper lt
    have own : b%576=82 := by rcases caller with h|h <;> omega
    have cc : c%576=82 := by omega
    have no : ¬Row314OwnThreeFourFive.Raised c := by unfold Row314OwnThreeFourFive.Raised; omega
    have value : price A X G c=low := by
      rw [Row314StratifiedPrice.at_noncomp5 G (by omega),Row314FootRank.price,if_neg no,
        if_neg (by omega),if_pos cc,if_pos foot]
    have cost : low≤price A X G b := by
      rw [Row314StratifiedPrice.at_noncomp5 G (by omega)]
      exact source own
    rw [weight,ThreeRow314Price.at_open314 liveC (by omega),ThreeRow314Price.at_open314 liveB (by omega),value]
    exact (Nat.mul_lt_mul_of_pos_left lt (by decide : 0<low)).trans_le (Nat.mul_le_mul_right _ cost)
  · intro b c caller liveB liveC donor row no no6 no1 smaller
    have own : b%576=82 := by rcases caller with h|h <;> omega
    have cOne : price A X G c=1 := by
      by_cases five : c%2304=2098
      · exact Row314StratifiedPrice.of_A G five no (included _ donor)
      rw [Row314StratifiedPrice.at_noncomp5 G five,Row314FootRank.price,if_neg no,if_neg no6,if_neg no1]
    have cost : low≤price A X G b := by
      rw [Row314StratifiedPrice.at_noncomp5 G (by omega)]
      exact source own
    rw [weight,ThreeRow314Price.at_open314 liveC row,ThreeRow314Price.at_open314 liveB (by omega),cOne,Nat.one_mul]
    exact smaller.trans_le (Nat.mul_le_mul_right _ cost)

theorem paid {A X : ℕ → Prop} {G : ℕ → ℕ} (included : ∀ b, Row314JointInterior.Donors b → A b)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ} (cell : Row314JointInterior.Interior h)
    (live : Live (82+288*h)) (below : TriplingAgreementBelowWith (weight A X G L) P (82+288*h)) :
    Q P (82+288*h) :=
  Row314InteriorTariff.paid (menu G L included) inv cell live below

#print axioms paid
end CollatzConjecture.Row314StratifiedInterior
