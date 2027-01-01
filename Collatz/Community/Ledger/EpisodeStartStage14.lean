import Collatz.Community.Ledger.EpisodeStartStage13

/- [lean-e] Episode-start stage 14 (draft, do-not-submit until stage 13
lands): combined consumer for lean-b21eeb7547dc. Under the explicit
span-value, value-change, window and successor-subset hypotheses,
every boundary successor is an episode start and the start count
decomposes as boundaries plus excess; with strictly more starts
than boundaries an excess start exists alongside. Cluster
construction supplied, not proved; census numbers and Collatz
dynamics are NOT established here. Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem boundaries_excess_of_value_change_window_subset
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
      starts.card = boundaries.card +
        (starts \ boundaries.image (fun d => d + 1)).card :=
  ⟨(boundaries_count_le_of_value_change_window_subset hval hactive
      hspan hchange hwin hsub).1,
    card_starts_eq_card_boundaries_add_excess hsub⟩

theorem exists_excess_of_value_change_window_card_lt
    {α : Type*} {x : ℕ → α} {G : ℕ} {spanValue : ℕ × ℕ → α}
    {spans : List (ℕ × ℕ)} {boundaries starts : Finset ℕ}
    (hval : ∀ s ∈ spans, ∀ e : ℕ, covers s e → spanValue s = x e)
    (hactive : ∀ d ∈ boundaries, activeCount spans d = 1)
    (hspan : ∀ d ∈ boundaries, ∃ t : ℕ × ℕ, t ∈ spans ∧
      covers t (d + 1))
    (hchange : ∀ d ∈ boundaries, x d ≠ x (d + 1))
    (hwin : ∀ d ∈ boundaries, ∀ p : ℕ, d + 1 - G ≤ p →
      p < d + 1 → x p ≠ x (d + 1))
    (hsub : boundaries.image (fun d => d + 1) ⊆ starts)
    (hlt : boundaries.card < starts.card) :
    (∀ d ∈ boundaries, ∃ t : ℕ × ℕ, t ∈ spans ∧ t.1 = d + 1 ∧
      IsEpisodeStart x G (x (d + 1)) (d + 1)) ∧
      ∃ s ∈ starts, s ∉ boundaries.image (fun d => d + 1) :=
  ⟨(boundaries_count_le_of_value_change_window_subset hval hactive
      hspan hchange hwin hsub).1,
    exists_excess_start_of_card_lt hsub hlt⟩

end CollatzConjecture.EpisodeStart
