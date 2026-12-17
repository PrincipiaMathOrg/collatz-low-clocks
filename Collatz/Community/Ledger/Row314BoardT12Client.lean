import Collatz.Community.Ledger.Row314BoardT12Family

namespace CollatzConjecture.Row314BoardT12Client

theorem whole (P : ℕ → Prop) : Row314BoardOriginalRemaining.Family P 25 :=
  Row314BoardT12Family.t12 P

theorem twenty_five {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔
      ∀ i : Fin 34, i.val < 24 ∨ i.val = 28 → Row314BoardOriginalRemaining.Family P i :=
  Row314BoardT12Family.remaining_iff inv

#check Row314BoardT12Family.remaining_count
#print axioms whole
#print axioms twenty_five
end CollatzConjecture.Row314BoardT12Client
