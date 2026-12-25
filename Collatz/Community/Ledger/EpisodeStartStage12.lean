import Collatz.Community.Ledger.EpisodeStartStage11

/- [lean-e] Episode-start stage 12 (draft, do-not-submit until stage 11
lands): excess-start counting for lean-b21eeb7547dc. If every boundary
successor lies in a finite start set, the starts not arising from
boundaries number exactly starts.card - boundaries.card; in
particular there are no excess starts iff the counts are equal.
Cluster construction, census numbers and Collatz dynamics are NOT
established here. Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem card_excess_starts
    {boundaries starts : Finset ℕ}
    (hsub : boundaries.image (fun d => d + 1) ⊆ starts) :
    (starts \ boundaries.image (fun d => d + 1)).card =
      starts.card - boundaries.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    card_boundaries_eq_card_successors]

theorem excess_starts_empty_iff_card_eq
    {boundaries starts : Finset ℕ}
    (hsub : boundaries.image (fun d => d + 1) ⊆ starts) :
    starts \ boundaries.image (fun d => d + 1) = ∅ ↔
      starts.card = boundaries.card := by
  constructor
  · intro h
    have hEq : starts = boundaries.image (fun d => d + 1) := by
      exact (Finset.sdiff_eq_empty_iff_subset.mp h).antisymm hsub
    rw [hEq, card_boundaries_eq_card_successors]
  · intro hcard
    rw [starts_eq_image_of_subset_card_eq hsub hcard]
    exact Finset.sdiff_self _

end CollatzConjecture.EpisodeStart
