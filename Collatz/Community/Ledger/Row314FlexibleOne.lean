import Collatz.Community.Ledger.Row314FlexiblePrice
import Collatz.Community.Ledger.Row314OwnOneCallerFee

namespace CollatzConjecture.Row314FlexibleOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314JointOwnOne (Donors)
open Row314FlexiblePrice (price weight)
open Row314OwnOneFullGradeTable (grade)
set_option exponentiation.threshold 2048

theorem tariff {S A X : ℕ → Prop} (included : ∀ b, Donors b → X b) :
    Row314OwnOneCallerFee.Tariff (price S A X grade) := by
  have old := Row314StratifiedOwnOne.tariff (A:=A) included
  constructor
  · exact fun _ one => Row314FlexiblePrice.own_cap grade one
  · intro b nr donor
    have group := donor.1
    rw [Row314FlexiblePrice.at_not_one grade (by omega)]
    exact old.five b nr donor
  · intro b nr one five
    rw [Row314FlexiblePrice.at_not_one grade one]
    exact old.other b nr one five

theorem paid {S A X : ℕ → Prop} (included : ∀ b, Donors b → X b)
    {P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (off : ¬S (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (weight S A X grade L) P (82+288*h)) : Q P (82+288*h) := by
  apply Row314OwnOneCallerFee.paid (tariff included) inv family _ live below
  exact (Row314FlexiblePrice.at_grade grade (by omega) off).ge

#print axioms paid
end CollatzConjecture.Row314FlexibleOne
