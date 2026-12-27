import Collatz.Community.Ledger.HeightOneDyadicRefinements
import Collatz.Community.Ledger.HeightOneOrdinaryBuyerMeeting

namespace CollatzConjecture.HeightOneDyadicRepresentativeReading
open HeightOneDyadicRefinements HeightOneOrdinaryBuyerMeeting

def Required (z : ℕ) : Prop := z%2=0 ∨ z%4=1
def Settled (z : ℕ) : Prop := Required z → Representative z

theorem both_of_persistent_failure (dense : DenseBuy Settled)
    (persistent : ∀ z, ¬Settled z → ∃ a d : ℕ, ∀ k, ¬Settled (a+2^d*k)) :
    Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
      OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 :=
  original_pair_of_representatives (all_of_failure_progression dense persistent)

theorem both_of_local_reading (dense : DenseBuy Settled)
    (reading : ∀ z, ∃ d : ℕ, ∀ k, Settled (z+2^d*k) ↔ Settled z) :
    Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
      OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 :=
  original_pair_of_representatives (all_of_local_reading dense reading)

#print axioms both_of_persistent_failure
#print axioms both_of_local_reading
end CollatzConjecture.HeightOneDyadicRepresentativeReading
