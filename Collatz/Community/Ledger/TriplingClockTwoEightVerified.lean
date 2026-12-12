import Collatz.Community.Ledger.TriplingClockTwoEightReduction
import Collatz.Community.Ledger.TriplingJoint224225SevenInterval

/-! Complete whole (2;2,4) at the Eight rank.
The numerical witness is the accepted common Seven tree, weakened by the
existing proved refinement adapter. Every comparison uses its own original
Eight-rank Below. The eight other physical callbacks remain explicit. -/
namespace CollatzConjecture.TriplingClockTwoEightVerified

theorem certified : TriplingClockTwoEight.Certified :=
  TriplingClockTwoEight.from_joint TriplingJoint224225SevenInterval.certified

theorem exact_target :
    ∃ t : TriplingLowClockTree.NCover,
      TriplingChargedClassRank.gSafe TriplingClockTwoEight.marks 38 38 t 2 1 = true :=
  certified

theorem target {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : Nat}
    (ou : Odd u) (ov : Odd v) (adm : (4*u)%9=1)
    (shape : 81*u=1+4*v)
    (below : TriplingAgreementBelowWith TriplingClockTwoEight.rank P (4*u)) :
    P u ↔ P v :=
  TriplingClockTwoEight.target_comparison certified hp ou ov adm shape below

theorem retained {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B d u g v : Nat}
    (pr : TriplingFiniteUpperParameters B d u g v) (adm : B%9=1)
    (outside : (g,d,triplingFiniteUpperPhase d u) ∉ TriplingClockTwoEight.profiles)
    (below : TriplingAgreementBelowWith TriplingClockTwoEight.rank P B) :
    P u ↔ P v :=
  TriplingClockTwoEight.outside_profiles certified hp pr adm outside below

theorem collatz (low : TriplingClockTwoEight.Remaining ReachesOne)
    (n : Nat) (pos : 0 < n) : ReachesOne n :=
  TriplingClockTwoEight.collatz certified low n pos

#print axioms certified
#print axioms exact_target
#print axioms target
#print axioms retained
#print axioms collatz
end CollatzConjecture.TriplingClockTwoEightVerified
