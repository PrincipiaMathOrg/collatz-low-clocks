import Collatz.Community.Ledger.Row314BoardGate20Family
import Collatz.Community.Ledger.Row314BoardGate22Remaining

namespace CollatzConjecture.Row314BoardGate20Remaining
open Row314BoardOriginalRemaining (Family)
open Row314CrossedFloorBatchCriterion (Remaining)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ ∀ i : Fin 34, (i.val < 21 ∧ i.val ≠ 15 ∧ i.val ≠ 19) ∨ i.val = 28 → Family P i := by
  rw [Row314BoardGate22Remaining.remaining_iff inv]
  constructor
  · intro all i hi
    exact all i (hi.imp (fun h => ⟨h.1,h.2.1⟩) id)
  · intro all i hi
    by_cases eqn : i = 19
    · subst i
      exact Row314BoardGate20Family.family20 inv
    have ne : i.val ≠ 19 := fun h => eqn (Fin.ext h)
    exact all i (hi.imp (fun h => ⟨h.1,h.2,ne⟩) id)

theorem remaining_count :
    (Finset.univ.filter (fun i : Fin 34 => (i.val < 21 ∧ i.val ≠ 15 ∧ i.val ≠ 19) ∨ i.val = 28)).card = 20 := by
  decide +kernel

end CollatzConjecture.Row314BoardGate20Remaining
