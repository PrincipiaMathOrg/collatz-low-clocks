import Collatz.Community.Ledger.SparseMeetLocalization

/-! # Bounded transfer from the sparse set

A quantitative form of `SparseMeetLocalization.stepOnS_iff_meets`, with no rank and no Below.

* `invariant_below_of_sparse`: for a shortcut-invariant `P` and a bound `N`, if
  `P B ↔ P (9B - 1)` holds at every sparse parent `B < 196609 * N`, then `P n ↔ P 1` for every
  `0 < n ≤ N`.
* `reach_below_of_sparse_meets`: if every sparse parent `B < 196609 * N` meets `9B - 1`, then every
  `0 < n ≤ N` reaches `1`.

So a verification of the meetings on the sparse parents below `196609 * N` is a verification of
the conjecture up to `N`; conversely a least counterexample `m` forces a failing sparse parent
below `196609 * m` (`ComponentMinimumSplitParent`). The proof is strong induction with the landed
source rule: a failed source-prefix test makes every request of the source sparse, and its parents
are below `196609` times the source.

A bounded consolidation statement; no link is proved. -/

namespace CollatzConjecture.BoundedSparseTransfer

open TriplingOneFamilySparseRequests OriginalWalletGraph

theorem invariant_below_of_sparse {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (N : ℕ)
    (h : ∀ B, 0 < B → TriplingMersenneSupport.S B → B < 196609 * N → (P B ↔ P (9*B-1))) :
    ∀ n, 0 < n → n ≤ N → (P n ↔ P 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pn le
    by_cases h1 : n = 1
    · rw [h1]
    · have step : ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y) := by
        cases test : drops n (Nat.size n) n with
        | true => exact drops_sound hp n _ _ test
        | false =>
          apply OneFamilyPaperSourceRule.sourceRule_paperRequests P hp n (by omega)
          intro r mem t src
          obtain ⟨stride, hb⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
          obtain ⟨pos, profile, bound⟩ := hb t
          have hit : sparse Nat.size TriplingMersenneSupport.paperRequests (parent r t) = true :=
            sparse_of_request mem stride profile (by simpa only [src] using test)
          rw [src] at bound
          exact h (parent r t) pos hit (lt_of_lt_of_le bound (Nat.mul_le_mul_left _ le))
      obtain ⟨y, py, lt, lab⟩ := step
      exact lab.trans (ih y lt py (by omega))

theorem reach_below_of_sparse_meets (N : ℕ)
    (h : ∀ B, 0 < B → TriplingMersenneSupport.S B → B < 196609 * N → Meet B (9*B-1)) :
    ∀ n, 0 < n → n ≤ N → ReachesOne n := by
  intro n pn le
  exact (invariant_below_of_sparse SparseMeetLocalization.reachesOne_step N
    (fun B pB hB lt => meet_label SparseMeetLocalization.reachesOne_step (h B pB hB lt))
    n pn le).mpr ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

#print axioms invariant_below_of_sparse
#print axioms reach_below_of_sparse_meets

end CollatzConjecture.BoundedSparseTransfer
