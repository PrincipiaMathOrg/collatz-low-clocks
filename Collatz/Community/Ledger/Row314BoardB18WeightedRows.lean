import Collatz.Community.Ledger.Row314BoardB18EqualMixed
import Collatz.Community.Ledger.Row314BoardB18Remove

namespace CollatzConjecture.Row314BoardB18WeightedRows
open Row314BoardB18Remove (Row)
open Row314WeightedRepresentatives (Rows Sparse)
open Row314CrossedFloorBatchCriterion (Remaining)

/-- B18 is certified under the original Mark, using the two source charts. -/
theorem b18 {M : ℕ} (pos : 0 < M) : Row M ⟨17,by decide⟩ :=
  Row314BoardB18Remove.b18 (Row314BoardB18EqualMixed.excluded_at pos)

/-- Retain the other weighted representatives and the original Sparse interface. -/
theorem rows {M : ℕ} (pos : 0<M)
    (rest : ∀ i : Fin 19, i.val≠15 → i.val≠17 → Row M i) : Rows M :=
  Row314BoardB18Remove.restore (Row314BoardB18EqualMixed.excluded_at pos) rest

theorem original_interfaces {M : ℕ} (pos : 0<M)
    (rest : ∀ i : Fin 19, i.val≠15 → i.val≠17 → Row M i) (left : Sparse M) :
    Remaining ReachesOne ∧ OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 :=
  Row314WeightedRepresentatives.original_interfaces pos (rows pos rest) left

#print axioms original_interfaces
end CollatzConjecture.Row314BoardB18WeightedRows
