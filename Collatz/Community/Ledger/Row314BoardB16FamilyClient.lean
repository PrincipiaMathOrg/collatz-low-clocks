import Collatz.Community.Ledger.Row314BoardB16Family
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

namespace CollatzConjecture.Row314BoardB16FamilyClient
open Row314BoardOriginalRemaining (Family)

theorem native_b16 : Family ReachesOne 15 := Row314BoardB16Family.b16 ReachesOne

theorem original_twenty_four :
    Row314CrossedFloorBatchCriterion.Remaining ReachesOne ↔
      ∀ i : Fin 34, (i.val < 24 ∧ i.val ≠ 15) ∨ i.val = 28 → Family ReachesOne i :=
  Row314BoardB16Family.remaining_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant

#print axioms original_twenty_four
end CollatzConjecture.Row314BoardB16FamilyClient
