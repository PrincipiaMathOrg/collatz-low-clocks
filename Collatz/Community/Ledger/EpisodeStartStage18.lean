import Collatz.Community.Ledger.EpisodeStartStage17

/- [lean-e] Episode-start stage 18 (draft, do-not-submit until stage 17
lands): combined consumer for lean-b21eeb7547dc. Under the explicit
span-value, value-change, window and successor-subset hypotheses,
every boundary successor is an episode start, the start set is the
union of boundary successors and excess starts, and the counts
decompose. Cluster construction supplied, not proved; census
numbers and Collatz dynamics are NOT established here.
Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem episode_starts_union_excess_of_value_change_window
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
      boundaries.image (fun d => d + 1) ∪
          (starts \ boundaries.image (fun d => d + 1)) = starts ∧
      starts.card = boundaries.card +
        (starts \ boundaries.image (fun d => d + 1)).card :=
  ⟨(boundaries_excess_of_value_change_window_subset hval hactive
      hspan hchange hwin hsub).1,
    successor_image_union_excess_eq_starts hsub,
    card_starts_eq_card_boundaries_add_excess hsub⟩

end CollatzConjecture.EpisodeStart
