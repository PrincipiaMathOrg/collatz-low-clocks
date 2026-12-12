import Collatz.Ledger.Row314BatchJointFrontier
import Collatz.Ledger.Row314PrimitiveLeafCriterion

namespace CollatzConjecture.Row314PrimitiveJointFrontier
open Row314CommonRank (Guard Below parent)
open Row314CrossedFloorBatchCriterion (weight)
open Row314PrimitiveLeafCriterion (Unsupported)
open Row314FootRank (Foot)
open ThreeLowPairRank (Q)
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314BatchFloorRay16.Cut (parent h) →
    ¬((parent h)%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r) →
    ¬((parent h)%576=82 ∧ Row314BatchMixedPrice.Covered (parent h)) →
    ¬Row314BatchJointFrontier.Quarter (parent h) → ¬Row314NestedPhysicalFamilies.Whole (parent h) →
    (Foot (parent h) ∨ Unsupported (parent h)) → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314BatchJointFrontier.Remaining P ↔ Remaining P := by
  constructor
  · intro old h gd cb paid seed ray covered mixed quarter whole _ below
    exact old h gd cb paid seed ray covered mixed quarter whole below
  · intro next h gd cb paid seed ray covered mixed quarter whole below
    by_cases keep : Foot (parent h) ∨ Unsupported (parent h)
    · exact next h gd cb paid seed ray covered mixed quarter whole keep below
    exact Row314PrimitiveLeafCriterion.pay (extra:=Extra) (fun _ p => Or.inl p) inv
      (Row314CostedPointed.only_height_one cb) (fun p => keep (.inl p))
      (fun fail => keep (.inr fail)) below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchJointFrontier.open_steps_iff.trans (remaining_iff invariant)

#print axioms remaining_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314PrimitiveJointFrontier
