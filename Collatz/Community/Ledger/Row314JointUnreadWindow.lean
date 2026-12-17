import Collatz.Community.Ledger.Row314JointPhysicalCharges

/-!
# A nonreaching input under `SparsePrior` yields an unread Sparse window

Part lean-2518b78c0a9e, from note n-34d0059154 (the B15 trade).

Under `SparsePrior B`, one positive input `z` that does not reach `1` produces a Sparse buyer `c`
with every premise of `Row314JointPhysicalCharges.UnreadSparse` up to `Below V`, a failed
comparison at `c`, and the window `B ≤ 2c < 393218 z`.

The proof composes landed lemmas.
* `OneFamilySparseLocalizedFailure.localized_of_missing_through` gives the least failed Sparse
  buyer `c` with `V c < 196609 z`. On Sparse, `V c = c`.
* `SparsePrior B` pays every such comparison with `2 V c < B`, so `B ≤ 2c`.
* `HeightOneSparseSixCharge.payment` and `OneFamilySparseBinaryJacobi.extended_payment` would pay
  `c` if it were read, as in `Row314JointPhysicalCharges.sparse_of_unread`. So `c` is `Unread`.

`reaches_of_window` is the contrapositive used by the B15 trade: paying the unread Sparse
comparisons in the window gives `ReachesOne z`.
-/

namespace CollatzConjecture.Row314JointUnreadWindow

open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open Row314JointPhysicalCharges (SparsePrior Unread)

/-- **The unread Sparse window.** Under `SparsePrior B`, a positive `z` that does not reach `1`
gives a failed unread Sparse comparison `c` with `B ≤ 2c < 393218 z`. -/
theorem unread_window {B z : ℕ} (prior : SparsePrior B) (pz : 0 < z) (miss : ¬ReachesOne z) :
    ∃ c, 0 < c ∧ S c ∧ Residual4 c ∧ Unread c ∧ TriplingAgreementBelowWith V ReachesOne c ∧
      ¬Q ReachesOne c ∧ B ≤ 2 * c ∧ 2 * c < 393218 * z := by
  obtain ⟨c, pc, sc, r4, lt, below, bad, _⟩ :=
    OneFamilySparseLocalizedFailure.localized_of_missing_through (Z := z) ⟨z, pz, le_rfl, miss⟩
  have rc : V c = c := TriplingOneFamilySparseRequests.rank_at_sparse sc
  rw [rc] at lt
  have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  have unread : Unread c := by
    refine ⟨fun six => ?_, fun other => ?_⟩
    · obtain ⟨lo, hi⟩ := HeightOneSparseSixCharge.payment inv six below
      exact bad (lo.trans hi.symm)
    · obtain ⟨lo, hi⟩ := OneFamilySparseBinaryJacobi.extended_payment inv other below
      exact bad (lo.trans hi.symm)
  have big : B ≤ 2 * c := by
    by_contra small
    exact bad (prior c pc sc r4 (by rw [rc]; omega) below)
  exact ⟨c, pc, sc, r4, unread, below, bad, big, by omega⟩

/-- **The window criterion.** Under `SparsePrior B`, paying the unread Sparse comparisons with
`B ≤ 2c < 393218 z` proves that `z` reaches `1`. -/
theorem reaches_of_window {B z : ℕ} (prior : SparsePrior B) (pz : 0 < z)
    (paid : ∀ c, 0 < c → S c → Residual4 c → Unread c →
      TriplingAgreementBelowWith V ReachesOne c → B ≤ 2 * c → 2 * c < 393218 * z →
        Q ReachesOne c) :
    ReachesOne z := by
  by_contra miss
  obtain ⟨c, pc, sc, r4, unread, below, bad, lo, hi⟩ := unread_window prior pz miss
  exact bad (paid c pc sc r4 unread below lo hi)

#print axioms unread_window
#print axioms reaches_of_window

end CollatzConjecture.Row314JointUnreadWindow
