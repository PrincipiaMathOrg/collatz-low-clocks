import Collatz.Community.Ledger.Row314BoardTernaryFamilies

namespace CollatzConjecture.Row314BoardTernaryFamiliesClient
open Row314BoardOriginalRemaining (Family)

theorem three (P : ℕ → Prop) : Family P 30 ∧ Family P 31 ∧ Family P 32 :=
  ⟨Row314BoardTernaryFamilies.t41 P,Row314BoardTernaryFamilies.t42 P,Row314BoardTernaryFamilies.t51 P⟩

theorem thirty_one {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔
      ∀ i : Fin 34, i ≠ 30 → i ≠ 31 → i ≠ 32 → Family P i :=
  Row314BoardTernaryFamilies.remaining_iff inv

#check Row314BoardTernaryFamilies.remaining_count
#print axioms three
#print axioms thirty_one
end CollatzConjecture.Row314BoardTernaryFamiliesClient
