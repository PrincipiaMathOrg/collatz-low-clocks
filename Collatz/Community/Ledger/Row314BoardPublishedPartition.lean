import Collatz.Community.Ledger.Row314BoardGate20Remaining
import Collatz.Community.Ledger.Row314BoardGate21Family

namespace CollatzConjecture.Row314BoardPublishedPartition

open Row314BoardOriginalRemaining (Family)
open Row314CrossedFloorBatchCriterion (Remaining)

/-- The indices of the remaining physical buyer families in the 34-row selector. -/
def Outstanding (i : Fin 34) : Prop :=
  (i.val < 19 ∧ i.val ≠ 15) ∨ i.val = 28

instance (i : Fin 34) : Decidable (Outstanding i) := by
  unfold Outstanding
  infer_instance

theorem nineteen : (Finset.univ.filter Outstanding).card = 19 := by decide +kernel

/-- Specialize the two original-price forest proofs in the actual fixed-P board. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ ∀ i : Fin 34, Outstanding i → Family P i := by
  rw [Row314BoardGate20Remaining.remaining_iff inv]
  constructor
  · intro all i hi
    unfold Outstanding at hi
    exact all i (by omega)
  · intro all i hi
    by_cases last : i = 20
    · subst i
      exact Row314BoardGate21Family.family21 inv
    · have different : i.val ≠ 20 := fun h => last (Fin.ext h)
      exact all i (by unfold Outstanding; omega)

end CollatzConjecture.Row314BoardPublishedPartition
