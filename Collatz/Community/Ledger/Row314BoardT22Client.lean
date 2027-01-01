import Collatz.Community.Ledger.Row314BoardT22Family

namespace CollatzConjecture.Row314BoardT22Client
open Row314BoardOriginalRemaining (Family)

theorem family27 (P : ℕ → Prop) : Family P 27 := Row314BoardT22Family.t22 P

theorem thirty {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔
      ∀ i : Fin 34, i ≠ 27 → i ≠ 30 → i ≠ 31 → i ≠ 32 → Family P i :=
  Row314BoardT22Family.remaining_iff inv

#check Row314BoardT22Family.remaining_count
#print axioms family27
#print axioms thirty
end CollatzConjecture.Row314BoardT22Client
