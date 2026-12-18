import Collatz.Community.Ledger.OneFamilySparseLiftRoster

namespace CollatzConjecture.OneFamilySparseLiftRosterClient
open OneFamilySparseLiftRoster (cells listed_count original_payment)
open HeightOneSparseJacobiOriginal (Accepts)
open TriplingOneFamilySparseRequests (Q)

theorem all_original : cells.length = 191 ∧
    ∀ {r h B : ℕ}, (r,h) ∈ cells → Accepts B r (2^h) →
      ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) → Q P B :=
  by
    refine ⟨listed_count, ?_⟩
    intro r h B member hit P inv
    exact original_payment member hit inv

theorem named_original {B : ℕ} (hit : Accepts B 252187466 (2^34)) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) : Q P B :=
  OneFamilySparsePhysicalLift.paid OneFamilySparsePhysicalLift.first_cell hit inv

#print axioms all_original
#print axioms named_original
end CollatzConjecture.OneFamilySparseLiftRosterClient
