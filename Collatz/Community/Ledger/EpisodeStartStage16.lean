import Collatz.Community.Ledger.EpisodeStartStage15

/- [lean-e] Episode-start stage 16 (draft, do-not-submit until stage 15
lands): combined consumer for lean-b21eeb7547dc. Under the explicit
span-value, value-change, window and successor-subset hypotheses
with strictly more starts than boundaries, there is an excess start
that no boundary precedes, alongside every boundary successor being
an episode start. Cluster construction supplied, not proved;
census numbers and Collatz dynamics are NOT established here.
Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem exists_unpreceded_start_of_value_change_window_card_lt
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
      ∃ s ∈ starts, ∀ d ∈ boundaries, d + 1 ≠ s := by
  obtain ⟨hep, s, hs, hnot⟩ :=
    exists_excess_of_value_change_window_card_lt hval hactive hspan
      hchange hwin hsub hlt
  exact ⟨hep, s, hs, fun d hd hds =>
    hnot (Finset.mem_image.mpr ⟨d, hd, hds⟩)⟩

end CollatzConjecture.EpisodeStart
