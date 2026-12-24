import Collatz.Community.Ledger.OneFamilySparsePairMinimum
import Collatz.Community.Ledger.Row314CoupledMinimaClient

namespace CollatzConjecture.OneFamilySparsePairMinimumClient
open OneFamilySparsePairMinimum
open Row314CrossedFloorBatchCriterion (Remaining)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

theorem original_interfaces : Representatives ↔ Remaining ReachesOne ∧ StepOn Residual4 := by
  constructor
  · intro reps
    have step := original_step_iff.mpr reps
    apply Row314CoupledMinimaClient.either_tied_payer
    intro x s pair _ _
    exact Or.inr (step ReachesOne OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
      s pair.sparse.fail.1 pair.live pair.fourth (Row314CoupledMinima.below pair.sparse))
  · exact fun both => original_step_iff.mp both.2

#print axioms original_interfaces
end CollatzConjecture.OneFamilySparsePairMinimumClient
