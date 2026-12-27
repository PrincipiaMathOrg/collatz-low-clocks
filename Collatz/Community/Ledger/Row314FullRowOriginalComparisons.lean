import Collatz.Community.Ledger.Row314FullPendingRow
import Collatz.Community.Ledger.Row314BoardOriginalRemaining
import Collatz.Community.Ledger.Row314RayFirstFailureCriteria

/-! Original Three Rows and Sparse comparisons at a single strict pending-row passage. -/
namespace CollatzConjecture.Row314FullRowOriginalComparisons
open Function Row314FullPendingRow
open Row314CommonRank (parent)
open Row314BoardOriginalRemaining (Required)

private theorem invariant_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    exact (inv n).trans (ih (shortcutStep n))

/-- The observed deadline suffices to compare every eligible label with the label at 1. -/
theorem label_at_pass {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {i H n : ℕ} (pass : W i H < 1/256) (hn : 0 < n) (within : n ≤ i) :
    P n ↔ P 1 := by
  obtain ⟨k, _, hit⟩ := hit_of_pass hn within pass
  simpa only [hit] using invariant_iter inv k n

/-- Both original finite interfaces use the same observation and invariant. -/
theorem purchases {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {i H : ℕ} (pass : W i H < 1/256) :
    (∀ u, 9 * parent (2*u) - 1 ≤ i → Required P u) ∧
    (∀ B, 0 < B → 9*B-1 ≤ i → TriplingOneFamilySparseRequests.Q P B) := by
  have pair (B : ℕ) (pos : 0 < B) (cap : 9*B-1 ≤ i) : P B ↔ P (9*B-1) :=
    (label_at_pass inv pass pos (by omega)).trans
      (label_at_pass inv pass (by omega) cap).symm
  constructor
  · intro u cap _guard _callback _unpaid _uncovered _below
    exact pair _ (by unfold parent; omega) cap
  · exact pair

/-- The original source, rank and fourth residual are retained in the Sparse callback. -/
theorem sparse_on_window {i H : ℕ} (pass : W i H < 1/256) :
    OneFamilyResidual.StepOn
      (fun B => TriplingFullHorizonResidual.Residual4 B ∧ 9*B-1 ≤ i) := by
  intro P inv B pos _source residual _below
  exact (purchases inv pass).2 B pos residual.2

/-- The two original obligations are equivalent to cofinal passage with any genuine
    nonnegative vacuum allowance leaving strict room at arbitrarily large indices. -/
theorem original_iff_passes (v : ℕ → ℝ) (nonneg : ∀ i, 0 ≤ v i)
    (room : ∀ N : ℕ, ∃ i ≥ N, v i < 1/256) :
    (Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
      OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4) ↔
    ∀ N : ℕ, ∃ i ≥ N, ∃ H, v i + W i H < 1/256 :=
  Row314RayFirstFailureCriteria.goals_iff.trans (cofinal_with_vacuum_iff v nonneg room).symm

end CollatzConjecture.Row314FullRowOriginalComparisons
