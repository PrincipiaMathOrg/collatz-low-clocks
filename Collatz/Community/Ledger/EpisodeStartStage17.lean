import Collatz.Community.Ledger.EpisodeStartStage16

/- [lean-e] Episode-start stage 17 (draft, do-not-submit until stage 16
lands): union decomposition for lean-b21eeb7547dc. Under the
successor-subset hypothesis the start set is exactly the disjoint
union (stage 13) of boundary successors and excess starts, with the
matching card identity. Cluster construction, census numbers and
Collatz dynamics are NOT established here. Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem successor_image_union_excess_eq_starts
    {boundaries starts : Finset ℕ}
    (hsub : boundaries.image (fun d => d + 1) ⊆ starts) :
    boundaries.image (fun d => d + 1) ∪
        (starts \ boundaries.image (fun d => d + 1)) = starts := by
  ext s
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hs | ⟨hs, -⟩)
    · exact hsub hs
    · exact hs
  · intro hs
    by_cases himg : s ∈ boundaries.image (fun d => d + 1)
    · exact Or.inl himg
    · exact Or.inr ⟨hs, himg⟩

theorem card_successor_image_union_excess
    {boundaries starts : Finset ℕ}
    (hsub : boundaries.image (fun d => d + 1) ⊆ starts) :
    (boundaries.image (fun d => d + 1) ∪
        (starts \ boundaries.image (fun d => d + 1))).card =
      starts.card := by
  rw [successor_image_union_excess_eq_starts hsub]

theorem excess_starts_subset_starts
    {boundaries starts : Finset ℕ} :
    starts \ boundaries.image (fun d => d + 1) ⊆ starts :=
  Finset.sdiff_subset

end CollatzConjecture.EpisodeStart
