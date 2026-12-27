import Collatz.Community.Ledger.TriplingSparseRankedPivots
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Reduction

/-! Concrete paper-bound consumers of the sparse-pivot criterion.
The numerical RayBounds premise is discharged by its accepted theorem.
The paper SourceRule and the absence of sparse pivots remain explicit inputs.
Credit: @edwinhou for the wallet and sparse ordered-pivot proofs.
-/
namespace CollatzConjecture.TriplingSparsePivotPaperCriterion
open TriplingRankedPivotCore TriplingMersenneSupport
open TriplingSparsePivotWallet TriplingSparseRankedPivots

theorem paper_below_iff_prior (raw : Raw) {P : ℕ → Prop} {k : ℕ}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) (sp : S (B k)) :
    TriplingAgreementBelowWith Cost P (B k) ↔ Prior P k :=
  below_iff_prior raw OneFamilyPaperRequestBounds.paper_ray_bounds hp sp

theorem paper_joined_iff_callback (raw : Raw) {k : ℕ} (sp : S (B k)) :
    SparseJoined k (B k) (U k) ↔
      ∀ P : ℕ → Prop, (∀ a, P a ↔ P (shortcutStep a)) → Callback P k :=
  joined_iff_callback raw OneFamilyPaperRequestBounds.paper_ray_bounds sp

theorem paper_constant_iff_sparse_pivots (raw : Raw) {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) :
    (∀ x, 0 < x → (P x ↔ P 1)) ↔
      ∀ k, SparsePivot k → (P (B k) ↔ P (U k)) :=
  constant_iff_sparse_pivots raw OneFamilyPaperRequestBounds.paper_ray_bounds hp

theorem paper_collatz_iff_no_sparse_pivots (raw : Raw) :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ k, ¬SparsePivot k :=
  collatz_iff_no_sparse_pivots raw OneFamilyPaperRequestBounds.paper_ray_bounds

theorem paper_collatz_iff_sparse_callbacks (raw : Raw) :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ k, S (B k) → ∀ P : ℕ → Prop,
        (∀ a, P a ↔ P (shortcutStep a)) → Callback P k :=
  collatz_iff_sparse_callbacks raw OneFamilyPaperRequestBounds.paper_ray_bounds

theorem paper_spans_positive (raw : Raw) {x y : ℕ}
    (xp : 0 < x) (yp : 0 < y) : SparseForest x y :=
  TriplingSparseRankedPivots.spans_positive raw
    OneFamilyPaperRequestBounds.paper_ray_bounds xp yp

theorem open_steps_of_no_sparse_pivots (raw : Raw)
    (none : ∀ k, ¬SparsePivot k) : NoNontrivialCycle ∧ NoDivergentOrbit :=
  open_steps_of_collatz ((paper_collatz_iff_no_sparse_pivots raw).mpr none)

theorem open_steps_iff_no_sparse_pivots (raw : Raw) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ k, ¬SparsePivot k := by
  constructor
  · intro h
    exact (paper_collatz_iff_no_sparse_pivots raw).mp
      (collatz_of_open_steps h.1 h.2)
  · exact open_steps_of_no_sparse_pivots raw

#print axioms paper_below_iff_prior
#print axioms paper_joined_iff_callback
#print axioms paper_constant_iff_sparse_pivots
#print axioms paper_collatz_iff_no_sparse_pivots
#print axioms paper_collatz_iff_sparse_callbacks
#print axioms paper_spans_positive
#print axioms open_steps_of_no_sparse_pivots
#print axioms open_steps_iff_no_sparse_pivots
end CollatzConjecture.TriplingSparsePivotPaperCriterion
