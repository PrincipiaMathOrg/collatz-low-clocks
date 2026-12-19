import Collatz.Community.Ledger.Row314StratifiedPrice
import Collatz.Community.Ledger.Row314OwnOneTariff

namespace CollatzConjecture.Row314StratifiedOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (factor idx low Foot)
open Row314OwnOneFullGradeTable (grade)
open Row314JointOwnOne (Donors)
open Row314StratifiedPrice (price weight)
set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

theorem tariff {A X : ℕ → Prop} (included : ∀ b, Donors b → X b) :
    Row314OwnOneTariff.Tariff (price A X grade) := by
  classical
  constructor
  · intro b one outside
    have unraised : ¬Row314OwnThreeFourFive.Raised b := by unfold Row314OwnThreeFourFive.Raised; omega
    rw [Row314StratifiedPrice.at_noncomp5 grade (by omega)]
    simp [Row314FootRank.price,unraised,show b%4608≠946 by omega,one,outside]
  · intro b one
    have unraised : ¬Row314OwnThreeFourFive.Raised b := by unfold Row314OwnThreeFourFive.Raised; omega
    rw [Row314StratifiedPrice.at_noncomp5 grade (by omega)]
    simp only [Row314FootRank.price,if_neg unraised,if_neg (show b%4608≠946 by omega),if_pos one]
    split
    · exact (by decide : low ≤ low * Row314CompSixRank.scale).trans (Row314FootRank.factor_ge _)
    · exact Nat.le_refl _
  · intro b good donor
    exact Row314StratifiedPrice.of_X grade donor.1 good (included b donor)
  · intro b good off1 off5
    rw [Row314StratifiedPrice.at_noncomp5 grade off5]
    simp only [Row314FootRank.price,if_neg good,if_neg off1]
    split <;> decide

theorem paid {A X : ℕ → Prop} (included : ∀ b, Donors b → X b)
    {P : ℕ → Prop} {h L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) (one : h%2=0)
    (outside : ¬Foot (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (weight A X grade L) P (82+288*h)) :
    Q P (82+288*h) :=
  Row314OwnOneTariff.paid (tariff included) inv one outside live below

#print axioms tariff
#print axioms paid
end CollatzConjecture.Row314StratifiedOwnOne
