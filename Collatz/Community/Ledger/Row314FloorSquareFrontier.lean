-- Community port of Collatz/Ledger/Row314FloorSquareFrontier.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314FloorSourceJointFrontier
import Collatz.Community.Ledger.Row314BatchSquareFrontier

namespace CollatzConjecture.Row314FloorSquareFrontier
open Row314CommonRank (Below Guard parent)
open Row314CrossedFloorBatchCriterion (weight)
open ThreeHeightSixGateCertificates (value)
open Row314FloorSourceJointFrontier (Stalled)
open ThreeLowPairRank (Q)
open private Extra Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314BatchFloorRay16.Cut (parent h) →
    ¬((parent h)%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r) →
    ¬((parent h)%576=82 ∧ Row314BatchMixedPrice.Covered (parent h)) →
    ¬Row314BatchJointFrontier.Quarter (parent h) → ¬Row314NestedPhysicalFamilies.Whole (parent h) →
    Stalled Extra (parent h) → (¬∃ t, parent h=value Row314FloorTerminalAudit.caller t) →
    (¬Row314BatchRationalSquare.Covered weight (parent h)) → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : Nat → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314FloorSourceJointFrontier.Remaining P ↔ Remaining P := by
  constructor
  · intro old h gd cb paid seed ray scales mixed quarter prior stuck newAP _ below
    exact old h gd cb paid seed ray scales mixed quarter prior stuck newAP below
  · intro next h gd cb paid seed ray scales mixed quarter prior stuck newAP below
    by_cases square : Row314BatchRationalSquare.Covered weight (parent h)
    · exact Row314BatchRationalSquare.pay inv square below
    exact next h gd cb paid seed ray scales mixed quarter prior stuck newAP square below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314FloorSourceJointFrontier.open_steps_iff.trans (remaining_iff invariant)

#print axioms remaining_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314FloorSquareFrontier
