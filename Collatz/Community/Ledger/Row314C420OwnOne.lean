import Collatz.Community.Ledger.Row314FlexiblePrice
import Collatz.Community.Ledger.Row314C420OwnOneJoin0
import Collatz.Community.Ledger.Row314C420OwnOneJoin1
import Collatz.Community.Ledger.Row314C420OwnOneJoin2
import Collatz.Community.Ledger.Row314C420OwnOneJoin3
import Collatz.Community.Ledger.Row314C420OwnOneJoin4
import Collatz.Community.Ledger.Row314C420OwnOneJoin5
import Collatz.Community.Ledger.Row314C420OwnOneJoin6
import Collatz.Community.Ledger.Row314C420OwnOneJoin7
import Collatz.Community.Ledger.Row314C420OwnOneJoin8

namespace CollatzConjecture.Row314C420OwnOne

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (Foot)
open Row314JointOwnOne
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem node3_0 (z : ℕ) : CoveredAt (0+3*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 0+3*z=0+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_0 (z/3) included inv positive live unpriced below
  · have eqn : 0+3*z=3+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_3 (z/3) included inv positive live unpriced below
  · have eqn : 0+3*z=6+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_6 (z/3) included inv positive live unpriced below

theorem node3_1 (z : ℕ) : CoveredAt (1+3*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 1+3*z=1+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_1 (z/3) included inv positive live unpriced below
  · have eqn : 1+3*z=4+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_4 (z/3) included inv positive live unpriced below
  · have eqn : 1+3*z=7+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_7 (z/3) included inv positive live unpriced below

theorem node3_2 (z : ℕ) : CoveredAt (2+3*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 2+3*z=2+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_2 (z/3) included inv positive live unpriced below
  · have eqn : 2+3*z=5+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_5 (z/3) included inv positive live unpriced below
  · have eqn : 2+3*z=8+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_8 (z/3) included inv positive live unpriced below

theorem node1_0 (z : ℕ) : CoveredAt (0+1*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 0+1*z=0+3*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node3_0 (z/3) included inv positive live unpriced below
  · have eqn : 0+1*z=1+3*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node3_1 (z/3) included inv positive live unpriced below
  · have eqn : 0+1*z=2+3*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node3_2 (z/3) included inv positive live unpriced below


theorem paid_of_fee {fee : ℕ → ℕ} {ceiling : ℕ} (included : Tariff fee)
    {P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (notFoot : CanPay fee (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (82+288*h)) : Q P (82+288*h) := by
  have eqn : 82+288*h=82+576*(h/2) := by omega
  rw [eqn] at live notFoot below ⊢
  have grounded := Row314OwnOneFullGradeTable.positive (h/2)
  simpa only [Nat.zero_add, Nat.one_mul] using
    (node1_0 (h/2) included inv (by simpa using grounded) (by simpa using live)
      (by simpa using notFoot) (by simpa using below))

theorem flexible {S A X : ℕ → Prop} (included : ∀ b, Row314C420OwnOne.Donors b → X b) :
    Tariff (Row314FlexiblePrice.price S A X grade) := by
  constructor
  · exact fun _ one => Row314FlexiblePrice.own_cap grade one
  · intro b nr donor
    have group := donor.1.1
    rw [Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_X grade group nr (included b donor)
  · intro b nr one five
    rw [Row314FlexiblePrice.at_not_one grade one,Row314StratifiedPrice.at_noncomp5 grade five]
    simp only [Row314FootRank.price,if_neg nr,if_neg one]
    split_ifs <;> decide

theorem paid {S A X : ℕ → Prop} (included : ∀ b, Row314C420OwnOne.Donors b → X b)
    {P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (off : ¬S (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X grade L) P (82+288*h)) : Q P (82+288*h) := by
  apply paid_of_fee (flexible included) inv family _ live below
  exact (Row314FlexiblePrice.at_grade grade (by omega) off).ge

#print axioms paid

end CollatzConjecture.Row314C420OwnOne
