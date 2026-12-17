import Collatz.Community.Ledger.Row314BoardPrefixCoefficients
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

namespace CollatzConjecture.Row314BoardPrefixCoefficientsClient

open Row314BoardPrefixRepresentatives (input buyer)
open Row314BoardPrefixCoefficients (marked shield)
open Row314BoardOriginalRemaining (Required Family)

/-- The exact original target, with its original predicate and weight. -/
theorem reachesOne :
    Row314CrossedFloorBatchCriterion.Remaining ReachesOne ↔
      (∀ i : Fin 34, i.val < 19 → i.val ≠ 15 → Family ReachesOne i) ∧
      ∀ j, (marked (buyer j) ∨ shield (buyer j)) → Required ReachesOne (input j) :=
  Row314BoardPrefixCoefficients.remaining_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant

theorem both_impossible (j : ℕ) : ¬(marked (buyer j) ∧ shield (buyer j)) :=
  fun h => Row314BoardPrefixCoefficients.separated j h.1 h.2

#print axioms reachesOne
#print axioms both_impossible
end CollatzConjecture.Row314BoardPrefixCoefficientsClient
