import Collatz.Community.Ledger.Row314FullRowOriginalComparisons

namespace CollatzConjecture.Row314FullRowOriginalComparisonsClient
open Row314FullPendingRow Row314FullRowOriginalComparisons

/-- One finite observation covers the physical buyers 82 and 10 on the two interfaces. -/
theorem row_737 {H : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (pass : W 737 H < 1/256) :
    Row314BoardOriginalRemaining.Required P 0 ∧ TriplingOneFamilySparseRequests.Q P 10 :=
  ⟨(purchases inv pass).1 0 (by decide), (purchases inv pass).2 10 (by decide) (by decide)⟩

theorem bounded_sparse {i H : ℕ} (pass : W i H < 1/256) :
    OneFamilyResidual.StepOn
      (fun B => TriplingFullHorizonResidual.Residual4 B ∧ 9*B-1 ≤ i) :=
  sparse_on_window pass

theorem original_from_passes (v : ℕ → ℝ) (nonneg : ∀ i, 0 ≤ v i)
    (room : ∀ N : ℕ, ∃ i ≥ N, v i < 1/256)
    (passes : ∀ N : ℕ, ∃ i ≥ N, ∃ H, v i + W i H < 1/256) :
    Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
      OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 :=
  (original_iff_passes v nonneg room).mpr passes

end CollatzConjecture.Row314FullRowOriginalComparisonsClient
