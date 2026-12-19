import Collatz.Community.Ledger.Row314BoardB16Family
import Collatz.Community.Ledger.Row314BoardGateFamilies

namespace CollatzConjecture.Row314BoardGateRemaining
open Row314BoardOriginalRemaining (Family)
open Row314CrossedFloorBatchCriterion (Remaining)

/-- The 21 binary families B01..B22 other than B16, and the one ternary T3.1. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ ∀ i : Fin 34, (i.val < 22 ∧ i.val ≠ 15) ∨ i.val = 28 → Family P i := by
  rw [Row314BoardB16Family.remaining_iff inv]
  constructor
  · intro all i hi
    exact all i (hi.imp (fun h => ⟨by omega,h.2⟩) id)
  · intro all i hi
    by_cases h22 : i = 22
    · subst i
      exact Row314BoardGateFamilies.family23 inv
    by_cases h23 : i = 23
    · subst i
      exact Row314BoardGateFamilies.family24 inv
    have n22 : i.val ≠ 22 := fun e => h22 (Fin.ext e)
    have n23 : i.val ≠ 23 := fun e => h23 (Fin.ext e)
    apply all i
    rcases hi with ⟨lt,ne⟩ | bound
    · exact Or.inl ⟨by omega,ne⟩
    · exact Or.inr bound

theorem remaining_count :
    (Finset.univ.filter (fun i : Fin 34 => (i.val < 22 ∧ i.val ≠ 15) ∨ i.val = 28)).card = 22 := by
  decide +kernel

#print axioms remaining_iff
#print axioms remaining_count
end CollatzConjecture.Row314BoardGateRemaining
