import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.Row314UndiscountedQuarterFamilies

namespace CollatzConjecture.Row314CrossedQuarterCriterion
open Row314CommonRank (parent Below)
open ThreeLowPairRank (Q)
open Row314CrossedFloorBatchCriterion (weight)
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h : ℕ, Row314CommonRank.Guard h → Callback h →
    ¬ Row314PaidCrossed.PaidCrossed weight h →
    ¬ Row314BatchSeedCriterion.Covered h →
    (¬∃ s : ℕ, Row314CommonRank.parent h = 8297248978 + 10871635968 * s ∧
      (s % 9 ∈ [3,6] ∨ s % 27 ∈ [2,9,17,18,19,23,25] ∨
       s % 81 ∈ [0,1,5,14,32,35,37,38,43,54,59,65] ∨
       s % 243 ∈ [7,16,22,27,28,41,55,67,74,88,94,115,122,136,148,149,175,178,188,202,215,236,242])) →
    Row314CommonRank.Below weight P (Row314CommonRank.parent h) →
    ThreeLowPairRank.Q P (Row314CommonRank.parent h)

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  classical
  refine Row314CrossedFloorBatchCriterion.open_steps_iff.trans ?_
  constructor
  · intro prior h guard callback unpaid uncovered _ below
    exact prior h guard callback unpaid uncovered below
  · intro rest h guard callback unpaid uncovered below
    by_cases hit : ∃ s : ℕ, Row314CommonRank.parent h = 8297248978 + 10871635968 * s ∧
      (s % 9 ∈ [3,6] ∨ s % 27 ∈ [2,9,17,18,19,23,25] ∨
       s % 81 ∈ [0,1,5,14,32,35,37,38,43,54,59,65] ∨
       s % 243 ∈ [7,16,22,27,28,41,55,67,74,88,94,115,122,136,148,149,175,178,188,202,215,236,242])
    · obtain ⟨s,addr,covered⟩ := hit
      change Below weight ReachesOne (parent h) at below
      change Q ReachesOne (parent h)
      rw [addr] at below ⊢
      have paid := Row314UndiscountedQuarterFamilies.children_paid
        (P := ReachesOne) (Extra := Extra) invariant s covered
      change Below weight ReachesOne (8297248978 + 10871635968 * s) →
        Q ReachesOne (8297248978 + 10871635968 * s) at paid
      exact paid below
    · exact rest h guard callback unpaid uncovered hit below

#print axioms Remaining
#print axioms open_steps_iff
end CollatzConjecture.Row314CrossedQuarterCriterion
