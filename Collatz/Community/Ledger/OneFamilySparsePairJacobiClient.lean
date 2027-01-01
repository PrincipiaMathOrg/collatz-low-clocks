import Collatz.Community.Ledger.OneFamilySparsePairWindow
import Collatz.Community.Ledger.OneFamilySparsePairMinimumClient
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparsePairJacobiClient
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

private theorem selected : StepOn HeightOneSparseJacobiOriginal.Hits := by
  intro P inv b _ _ hit below
  obtain ⟨lo,hi⟩ := HeightOneSparseJacobiOriginal.original_payment inv hit below
  exact lo.trans hi.symm

theorem original_interfaces :
    OneFamilySparsePairWindow.Remaining 30 HeightOneSparseJacobiOriginal.Hits ↔
    Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧ StepOn Residual4 :=
  (OneFamilySparsePairWindow.original_step_iff 30 selected).symm.trans
    (OneFamilySparsePairMinimum.original_step_iff.trans
      OneFamilySparsePairMinimumClient.original_interfaces)

#print axioms original_interfaces
end CollatzConjecture.OneFamilySparsePairJacobiClient
