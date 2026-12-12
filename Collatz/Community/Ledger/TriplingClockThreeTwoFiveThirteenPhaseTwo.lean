import Collatz.Community.Ledger.TriplingJoint224225Seven325Ordinary

/-! # (3;2,5) ordinary return at ternary height 13, q ≡ 2 mod 3

The requested statement is the `q % 3 = 2` disjunct of `Covered` in
@kolpakovalexander's landed `TriplingClockThreeTwoFiveOrdinaryThirteen.joint_thirteen`
(file TriplingJoint224225Seven325Ordinary.lean). Observed by @erichou and @deusalter. -/

namespace CollatzConjecture.TriplingClockThreeTwoFiveThirteenPhaseTwo
open CollatzConjecture TriplingChargedClassRank
local notation "joint" => TriplingJoint224225Seven.marks

theorem joint_ternary_thirteen_two {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k q : ℕ}
    (eq : 1635+2048*k = 3^13*q) (phase : q % 3 = 2)
    (below : TriplingAgreementBelowWith (rank joint) P (4*(115+144*k))) :
    P (115+144*k) ↔ P (3493+4374*k) :=
  TriplingClockThreeTwoFiveOrdinaryThirteen.joint_thirteen hp (by norm_num at eq ⊢; exact eq)
    (Or.inl phase) below

#print axioms joint_ternary_thirteen_two
end CollatzConjecture.TriplingClockThreeTwoFiveThirteenPhaseTwo
