import Collatz.Community.Ledger.EpisodeStartStage9

/- [lean-e] Episode-start stage 10 (draft, do-not-submit until stage 9
lands): counting packaging for lean-b21eeb7547dc. Successors of a
finite boundary set are distinct; if a finite start set equals the
successor image, its card equals the boundary card; combined with
stage 9, under the explicit span-value, value-change and window
hypotheses (cluster construction supplied, not proved) every
successor is an episode start and the counts agree. Census numbers
and Collatz dynamics are NOT established here. Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem succ_injOn_boundaries {boundaries : Finset ℕ} :
    Set.InjOn (fun d : ℕ => d + 1) boundaries := by
  intro a _ b _ hab
  simpa using hab

theorem card_starts_eq_card_boundaries_of_eq_image
    {boundaries starts : Finset ℕ}
    (hstarts : starts = boundaries.image (fun d => d + 1)) :
    starts.card = boundaries.card := by
  rw [hstarts]
  exact card_boundaries_eq_card_successors

theorem boundaries_count_eq_of_value_change_window {α : Type*}
    {x : ℕ → α} {G : ℕ} {spanValue : ℕ × ℕ → α}
    {spans : List (ℕ × ℕ)} {boundaries starts : Finset ℕ}
    (hval : ∀ s ∈ spans, ∀ e : ℕ, covers s e → spanValue s = x e)
    (hactive : ∀ d ∈ boundaries, activeCount spans d = 1)
    (hspan : ∀ d ∈ boundaries, ∃ t : ℕ × ℕ, t ∈ spans ∧
      covers t (d + 1))
    (hchange : ∀ d ∈ boundaries, x d ≠ x (d + 1))
    (hwin : ∀ d ∈ boundaries, ∀ p : ℕ, d + 1 - G ≤ p →
      p < d + 1 → x p ≠ x (d + 1))
    (hstarts : starts = boundaries.image (fun d => d + 1)) :
    (∀ d ∈ boundaries, ∃ t : ℕ × ℕ, t ∈ spans ∧ t.1 = d + 1 ∧
      IsEpisodeStart x G (x (d + 1)) (d + 1)) ∧
      starts.card = boundaries.card := by
  have hmem : ∀ d ∈ boundaries, d + 1 ∈ starts := by
    intro d hd
    rw [hstarts]
    exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
  exact ⟨(boundaries_value_change_window hval hactive hspan hchange
    hwin hmem).1,
    card_starts_eq_card_boundaries_of_eq_image hstarts⟩

end CollatzConjecture.EpisodeStart
