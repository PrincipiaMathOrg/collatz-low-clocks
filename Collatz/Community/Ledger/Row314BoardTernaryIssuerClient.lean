import Collatz.Community.Ledger.Row314BoardTernaryIssuerFamilies

namespace CollatzConjecture.Row314BoardTernaryIssuerClient
open Row314BoardOriginalRemaining (Family)
open Row314BoardTernaryIssuerFamilies (t11 t21 t32 t52)

theorem four (P : ℕ → Prop) : Family P 24 ∧ Family P 26 ∧ Family P 29 ∧ Family P 33 :=
  ⟨t11 P,t21 P,t32 P,t52 P⟩

theorem twenty_six {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔
      ∀ i : Fin 34, i ≠ 24 → i ≠ 26 → i ≠ 27 → i ≠ 29 → i ≠ 30 →
        i ≠ 31 → i ≠ 32 → i ≠ 33 → Family P i :=
  Row314BoardTernaryIssuerFamilies.remaining_iff inv

#check Row314BoardTernaryIssuerFamilies.remaining_count
#print axioms four
#print axioms twenty_six
end CollatzConjecture.Row314BoardTernaryIssuerClient
