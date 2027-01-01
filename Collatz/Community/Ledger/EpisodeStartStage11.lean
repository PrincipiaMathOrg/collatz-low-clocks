import Collatz.Community.Ledger.EpisodeStartStage10

/- [lean-e] Episode-start stage 11 (draft, do-not-submit until stage 10
lands): subset/equality counting packaging for lean-b21eeb7547dc.
If every boundary successor lies in a finite start set, the boundary
count is at most the start count; equality of counts forces the start
set to be exactly the successor image. Combined consumer under the
explicit span-value, value-change and window hypotheses (cluster
construction supplied, not proved). Census numbers and Collatz
dynamics are NOT established here. Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem card_boundaries_le_of_successors_subset
    {boundaries starts : Finset ℕ}
    (hsub : boundaries.image (fun d => d + 1) ⊆ starts) :
    boundaries.card ≤ starts.card := by
  rw [← card_boundaries_eq_card_successors]
  exact Finset.card_le_card hsub

theorem starts_eq_image_of_subset_card_eq
    {boundaries starts : Finset ℕ}
    (hsub : boundaries.image (fun d => d + 1) ⊆ starts)
    (hcard : starts.card = boundaries.card) :
    starts = boundaries.image (fun d => d + 1) := by
  exact (Finset.eq_of_subset_of_card_le hsub
    (le_of_eq (by rw [hcard,
      card_boundaries_eq_card_successors]))).symm

theorem boundaries_count_le_of_value_change_window_subset
    {α : Type*} {x : ℕ → α} {G : ℕ} {spanValue : ℕ × ℕ → α}
    {spans : List (ℕ × ℕ)} {boundaries starts : Finset ℕ}
    (hval : ∀ s ∈ spans, ∀ e : ℕ, covers s e → spanValue s = x e)
    (hactive : ∀ d ∈ boundaries, activeCount spans d = 1)
    (hspan : ∀ d ∈ boundaries, ∃ t : ℕ × ℕ, t ∈ spans ∧
      covers t (d + 1))
    (hchange : ∀ d ∈ boundaries, x d ≠ x (d + 1))
    (hwin : ∀ d ∈ boundaries, ∀ p : ℕ, d + 1 - G ≤ p →
      p < d + 1 → x p ≠ x (d + 1))
    (hsub : boundaries.image (fun d => d + 1) ⊆ starts) :
    (∀ d ∈ boundaries, ∃ t : ℕ × ℕ, t ∈ spans ∧ t.1 = d + 1 ∧
      IsEpisodeStart x G (x (d + 1)) (d + 1)) ∧
      boundaries.card ≤ starts.card := by
  have hmem : ∀ d ∈ boundaries, d + 1 ∈ starts := by
    intro d hd
    exact hsub (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
  exact ⟨(boundaries_value_change_window hval hactive hspan hchange
    hwin hmem).1,
    card_boundaries_le_of_successors_subset hsub⟩

end CollatzConjecture.EpisodeStart
