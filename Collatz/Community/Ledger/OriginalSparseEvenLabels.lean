import Collatz.Community.Ledger.OriginalSparseEvenCriterion
import Collatz.Community.Ledger.OriginalSparseComponentSeparation
namespace CollatzConjecture.OriginalSparseEvenLabels
open OriginalSparseEvenCriterion (Keep gate)
open OriginalSparseComponentSeparation (BoundedOutsideOne)
open private bounded_invariant boundedOutsideOne_invariant from Collatz.Community.Ledger.OriginalSparseComponentSeparation

/-- The same computable indices test boundedness without a cycle hypothesis. -/
theorem divergence_iff : NoDivergentOrbit ↔
    ∀ k,Keep k → (HasBoundedOrbit (gate k)↔HasBoundedOrbit (9*gate k-1)) :=
  OriginalSparseComponentSeparation.noDivergentOrbit_iff_band_labels.trans
    ((OriginalSparseComponentSeparation.constant_iff_band_labels bounded_invariant).symm.trans
    (OriginalSparseEvenCriterion.criterion bounded_invariant))

/-- The cycle test uses the bounded-outside-one label without a global bound on orbits. -/
theorem cycle_iff : NoNontrivialCycle ↔
    ∀ k,Keep k → (BoundedOutsideOne (gate k)↔BoundedOutsideOne (9*gate k-1)) :=
  OriginalSparseComponentSeparation.noNontrivialCycle_iff_band_labels.trans
    ((OriginalSparseComponentSeparation.constant_iff_band_labels boundedOutsideOne_invariant).symm.trans
    (OriginalSparseEvenCriterion.criterion boundedOutsideOne_invariant))
#print axioms divergence_iff
#print axioms cycle_iff
end CollatzConjecture.OriginalSparseEvenLabels
