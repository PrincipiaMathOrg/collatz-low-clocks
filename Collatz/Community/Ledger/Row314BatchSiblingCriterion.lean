import Collatz.Community.Ledger.Row314BatchTerminalResidues
import Collatz.Community.Ledger.Row314BatchSiblingCircuits

namespace CollatzConjecture.Row314BatchSiblingCriterion

open Row314CommonRank (parent Guard Paid Below)
open Row314BatchPointed (Callback weight)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- The geometric stock purchases and the two selected-owner sibling purchases
    are all charged at the original Batch weight. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬Row314Cell28ThreeGates.Whole h → ¬Row314MiddleThreeFloorCuts.Selected h →
    ¬Row314BatchSiblingCircuits.Cut (parent h) → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314BatchTerminalProof.Remaining P ↔ Remaining P := by
  constructor
  · intro all h g cb np nc nw ns _ below
    exact all h g cb np nc nw ns below
  · intro rest h g cb np nc nw ns below
    by_cases purchased : Row314BatchSiblingCircuits.Cut (parent h)
    · exact Row314BatchSiblingCircuits.cut_pay inv purchased below
    exact rest h g cb np nc nw ns purchased below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchTerminalProof.open_steps_iff.trans (remaining_iff invariant)

#print axioms remaining_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314BatchSiblingCriterion
