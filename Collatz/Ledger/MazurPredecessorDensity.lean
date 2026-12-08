import Collatz.Ledger.PredecessorCountBridge
import Erdos1135.ND.PositiveDensity.GeneralTargetPositiveDensity

namespace CollatzConjecture

/-- Mazur's predecessor-density theorem in the form used by the divergence reductions. -/
theorem positiveUnitPredecessorMass_fromMazur : PositiveUnitPredecessorMass := by
  apply positiveUnitPredecessorMass_of_countBelow
  intro a ha hthree
  exact Erdos1135.ND.PositiveDensity.generalTarget_predecessors_positive_lower_density ha hthree

#print axioms positiveUnitPredecessorMass_fromMazur

end CollatzConjecture