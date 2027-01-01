import Collatz.Community.Ledger.HeightOnePairedRecords
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

namespace CollatzConjecture.HeightOnePairedThree

open HeightOnePairedRecords (Earlier)
open Row314CommonRank (Guard parent Below)
open Row314CrossedFloorBatchCriterion (weight Remaining)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

def Representatives (clock : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed weight h →
    ¬Row314BatchSeedCriterion.Covered h →
    ¬Earlier shortcutStep weight (clock (parent h)) (parent h) →
    Below weight P (parent h) → ThreeLowPairRank.Q P (parent h)

theorem original_iff (clock : ℕ → ℕ) (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ Representatives clock P := by
  constructor
  · intro done h g cb unpaid covered _ below
    exact done h g cb unpaid covered below
  · intro done h g cb unpaid covered below
    by_cases hit : Earlier shortcutStep weight (clock (parent h)) (parent h)
    · exact HeightOnePairedRecords.comparison inv hit below
    · exact done h g cb unpaid covered hit below

#print axioms original_iff
end CollatzConjecture.HeightOnePairedThree
