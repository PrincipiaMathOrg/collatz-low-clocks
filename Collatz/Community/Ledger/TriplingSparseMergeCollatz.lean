import Collatz.Community.Ledger.TriplingSparseMergeDescents
import Collatz.Community.Ledger.OneFamilyReduction

namespace CollatzConjecture.TriplingSparseMergeCollatz
open Function TriplingAffineRoute TriplingOneFamilySparseRequests TriplingSparseMergeDescents

/-! The merge-certificate callback, carried to the Collatz statement itself.

`TriplingSparseMergeDescents.agreement_of_mergeCerts` closes the one-family
comparison for every admitted parent. The landed one-family reduction turns the
comparisons on profile (2;1,4) into `ReachesOne`, so a merge certificate at
every sparse parent is already the whole conjecture.
-/

/-- `ReachesOne` is invariant under the shortcut step. -/
theorem reachesOne_shortcut (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- A label-free merge certificate at every sparse parent of the one-family
request set gives the Collatz conjecture. -/
theorem collatz_of_sparse_mergeCerts {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    (certs : ∀ B, 0 < B → sparse fuel rays B = true → MergeCert K B)
    (n : ℕ) (pos : 0 < n) : ReachesOne n := by
  refine OneFamilyReduction.collatz_of_profile214 (fun k => ?_) n pos
  exact agreement_of_mergeCerts raw bounds reachesOne_shortcut certs
    (by omega) (by omega)

#print axioms reachesOne_shortcut
#print axioms collatz_of_sparse_mergeCerts
end CollatzConjecture.TriplingSparseMergeCollatz
