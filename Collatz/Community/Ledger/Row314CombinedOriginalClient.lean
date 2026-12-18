import Collatz.Community.Ledger.Row314BoardB18B19WeightedRows
import Collatz.Community.Ledger.Row314BoardB19Seventeen

namespace CollatzConjecture.Row314CombinedOriginalClient

open Row314BoardB18Remove (Row)
open Row314WeightedRepresentatives (Sparse)

theorem sixteen {M : ℕ} (positive : 0 < M)
    (other : ∀ i : Fin 19, i.val ≠ 15 → i.val ≠ 17 → i.val ≠ 18 → Row M i)
    (sparse : Sparse M) :
    Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
      OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 :=
  Row314BoardB18B19WeightedRows.original_interfaces positive other sparse

example : ((List.finRange 19).filter (fun i => i.val != 15 && i.val != 17 && i.val != 18)).length = 16 := by
  decide

#print axioms sixteen
#print axioms Row314BoardB19Seventeen.original_interfaces

end CollatzConjecture.Row314CombinedOriginalClient
