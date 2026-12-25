import Collatz.Community.Ledger.EpisodeStartStage12

/- [lean-e] Episode-start stage 13 (draft, do-not-submit until stage 12
lands): excess-start positivity and decomposition for
lean-b21eeb7547dc. The excess starts are disjoint from the boundary
successor image, their count is positive iff there are strictly more
starts than boundaries (in which case an excess start exists), and
starts.card decomposes as boundaries.card plus the excess count.
Cluster construction, census numbers and Collatz dynamics are NOT
established here. Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem excess_starts_disjoint_image
    {boundaries starts : Finset ℕ} :
    Disjoint (starts \ boundaries.image (fun d => d + 1))
      (boundaries.image (fun d => d + 1)) := by
  rw [Finset.disjoint_left]
  intro s hs
  exact (Finset.mem_sdiff.mp hs).2

theorem card_starts_eq_card_boundaries_add_excess
    {boundaries starts : Finset ℕ}
    (hsub : boundaries.image (fun d => d + 1) ⊆ starts) :
    starts.card = boundaries.card +
      (starts \ boundaries.image (fun d => d + 1)).card := by
  have hle := card_boundaries_le_of_successors_subset hsub
  have hex := card_excess_starts hsub
  omega

theorem excess_starts_card_pos_iff_card_lt
    {boundaries starts : Finset ℕ}
    (hsub : boundaries.image (fun d => d + 1) ⊆ starts) :
    0 < (starts \ boundaries.image (fun d => d + 1)).card ↔
      boundaries.card < starts.card := by
  rw [card_excess_starts hsub, Nat.sub_pos_iff_lt]

theorem exists_excess_start_of_card_lt
    {boundaries starts : Finset ℕ}
    (hsub : boundaries.image (fun d => d + 1) ⊆ starts)
    (hlt : boundaries.card < starts.card) :
    ∃ s ∈ starts, s ∉ boundaries.image (fun d => d + 1) := by
  have hpos : 0 <
      (starts \ boundaries.image (fun d => d + 1)).card :=
    (excess_starts_card_pos_iff_card_lt hsub).mpr hlt
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  exact ⟨s, (Finset.mem_sdiff.mp hs).1, (Finset.mem_sdiff.mp hs).2⟩

end CollatzConjecture.EpisodeStart
