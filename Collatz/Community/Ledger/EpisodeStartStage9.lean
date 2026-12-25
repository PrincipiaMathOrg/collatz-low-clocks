import Collatz.Community.Ledger.EpisodeStartStage8

/- [lean-e] Episode-start stage 9 (draft, do-not-submit until stage 8
lands): combined consumer for lean-b21eeb7547dc. At an
activeCount = 1 boundary d, under the explicit span-value hypothesis
(cluster construction supplied, not proved), a value change
x d != x (d+1), a span covering d+1, and the no-occurrence window
form of cluster maximality, the covering span starts exactly at
d+1 and d+1 is an episode start. Finite-boundary version included.
Census numbers and Collatz dynamics are NOT established here.
Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem episodeStart_succ_of_value_change_window {α : Type*}
    {x : ℕ → α} {G : ℕ} {spanValue : ℕ × ℕ → α}
    {spans : List (ℕ × ℕ)} {d : ℕ} {t : ℕ × ℕ}
    (hval : ∀ s ∈ spans, ∀ e : ℕ, covers s e → spanValue s = x e)
    (hactive : activeCount spans d = 1)
    (htmem : t ∈ spans) (htcov : covers t (d + 1))
    (hchange : x d ≠ x (d + 1))
    (hwin : ∀ p : ℕ, d + 1 - G ≤ p → p < d + 1 → x p ≠ x (d + 1)) :
    t.1 = d + 1 ∧ IsEpisodeStart x G (x (d + 1)) (d + 1) :=
  episodeStart_succ_of_activeCount_one_value_change hval hactive
    htmem htcov hchange (gap_of_no_occurrence_window hwin)

theorem boundaries_value_change_window {α : Type*} {x : ℕ → α}
    {G : ℕ} {spanValue : ℕ × ℕ → α} {spans : List (ℕ × ℕ)}
    {boundaries starts : Finset ℕ}
    (hval : ∀ s ∈ spans, ∀ e : ℕ, covers s e → spanValue s = x e)
    (hactive : ∀ d ∈ boundaries, activeCount spans d = 1)
    (hspan : ∀ d ∈ boundaries, ∃ t : ℕ × ℕ, t ∈ spans ∧
      covers t (d + 1))
    (hchange : ∀ d ∈ boundaries, x d ≠ x (d + 1))
    (hwin : ∀ d ∈ boundaries, ∀ p : ℕ, d + 1 - G ≤ p →
      p < d + 1 → x p ≠ x (d + 1))
    (hstarts : ∀ d ∈ boundaries, d + 1 ∈ starts) :
    (∀ d ∈ boundaries, ∃ t : ℕ × ℕ, t ∈ spans ∧ t.1 = d + 1 ∧
      IsEpisodeStart x G (x (d + 1)) (d + 1)) ∧
      boundaries.card ≤ starts.card := by
  refine boundaries_successors_are_starts hactive ?_ ?_ hstarts
  · intro d hd
    obtain ⟨t, htmem, htcov⟩ := hspan d hd
    exact ⟨t, htmem, htcov,
      new_span_of_value_change hval htmem htcov (hchange d hd)⟩
  · intro d hd
    exact gap_of_no_occurrence_window (hwin d hd)

end CollatzConjecture.EpisodeStart
