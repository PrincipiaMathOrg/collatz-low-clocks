import Collatz.Community.Ledger.BoundedSparseTransfer
import Collatz.Community.Ledger.SplitParentWindow
import Collatz.Community.Ledger.SparsePairSufficientSet

/-! # Verification sandwich and the split parent of a non-reaching integer

* `meets_below_of_reach`: if every `0 < n ≤ M` reaches `1`, then every `B > 0` with `9B - 1 ≤ M`
  meets `9B - 1`.
* `sandwich`: for every `N`,
  (all `0 < n ≤ 9 * 196609 * N` reach `1`) → (every sparse `B < 196609 * N` meets `9B - 1`)
  → (all `0 < n ≤ N` reach `1`).
  So the sparse meeting statement up to `196609 * N` lies between two ordinary verification
  statements, at heights `N` and `9 * 196609 * N`.
* `not_reaching_split_parent`: every `x > 0` that does not reach `1` (in particular any point of a
  nontrivial cycle or of a divergent orbit) has in its component a least positive member `m > 1`
  and a sparse parent `B` with `m ≤ 9B - 1`, `B < 196609 * m` and exactly one of `B`, `9B - 1` in
  the component of `x`.

Consolidation statements; no link is proved. -/

namespace CollatzConjecture.SparseVerificationSandwich

open OriginalWalletGraph

theorem meets_below_of_reach (M : ℕ) (h : ∀ n, 0 < n → n ≤ M → ReachesOne n)
    (B : ℕ) (pB : 0 < B) (le : 9*B-1 ≤ M) : Meet B (9*B-1) :=
  SparsePairSufficientSet.meet_of_reach (h B pB (by omega)) (h (9*B-1) (by omega) le)

theorem sandwich (N : ℕ) :
    ((∀ n, 0 < n → n ≤ 9 * 196609 * N → ReachesOne n) →
      ∀ B, 0 < B → TriplingMersenneSupport.S B → B < 196609 * N → Meet B (9*B-1)) ∧
    ((∀ B, 0 < B → TriplingMersenneSupport.S B → B < 196609 * N → Meet B (9*B-1)) →
      ∀ n, 0 < n → n ≤ N → ReachesOne n) :=
  ⟨fun h B pB _ lt => meets_below_of_reach _ h B pB (by omega),
    BoundedSparseTransfer.reach_below_of_sparse_meets N⟩

theorem not_reaching_split_parent {x : ℕ} (px : 0 < x) (h : ¬ ReachesOne x) :
    ∃ m B, Meet x m ∧ 1 < m ∧ (∀ y, 0 < y → Meet x y → m ≤ y) ∧
      0 < B ∧ TriplingMersenneSupport.S B ∧ m ≤ 9*B-1 ∧ B < 196609 * m ∧
      ¬ (Meet x B ↔ Meet x (9*B-1)) :=
  SplitParentWindow.component_split_parent px
    (fun mt => h ((meet_label SparseMeetLocalization.reachesOne_step mt).mpr
      ComponentMinimumSplitParent.reachesOne_one))

#print axioms sandwich
#print axioms not_reaching_split_parent

end CollatzConjecture.SparseVerificationSandwich
