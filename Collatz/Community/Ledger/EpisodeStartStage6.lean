import Collatz.Community.Ledger.EpisodeStartStage5

/- [lean-e] Episode-start stage 6 (draft, do-not-submit until stage 5
lands): consumer packaging for lean-b21eeb7547dc. A finite set of
activeCount = 1 boundaries, each with a new span covering d+1 and the
explicit gap hypothesis (cluster maximality, supplied not proved),
has every successor d+1 an episode start whose new span starts
exactly at d+1, and the successor map is injective, so the boundary
count equals the successor-start count and is at most the card of any
finite start set containing the successors. The cluster construction
from occurrences, census numbers, and Collatz dynamics are NOT
established here. Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem boundaries_successors_are_starts {α : Type*} {x : ℕ → α}
    {G : ℕ} {spans : List (ℕ × ℕ)} {boundaries starts : Finset ℕ}
    (hactive : ∀ d ∈ boundaries, activeCount spans d = 1)
    (hnewspan : ∀ d ∈ boundaries, ∃ t : ℕ × ℕ, t ∈ spans ∧
      covers t (d + 1) ∧ (∀ s ∈ spans, covers s d → t ≠ s))
    (hgap : ∀ d ∈ boundaries, ∀ p : ℕ, p < d + 1 →
      x p = x (d + 1) → G < d + 1 - p)
    (hstarts : ∀ d ∈ boundaries, d + 1 ∈ starts) :
    (∀ d ∈ boundaries, ∃ t : ℕ × ℕ, t ∈ spans ∧ t.1 = d + 1 ∧
      IsEpisodeStart x G (x (d + 1)) (d + 1)) ∧
      boundaries.card ≤ starts.card := by
  constructor
  · intro d hd
    obtain ⟨t, htmem, htcov, hnew⟩ := hnewspan d hd
    obtain ⟨ht1, hstart⟩ := episodeStart_succ_of_activeCount_one
      (hactive d hd) htmem htcov hnew (hgap d hd)
    exact ⟨t, htmem, ht1, hstart⟩
  · exact card_boundaries_le_card_starts hstarts

theorem card_boundaries_eq_card_successors {boundaries : Finset ℕ} :
    (boundaries.image (fun d => d + 1)).card = boundaries.card := by
  apply Finset.card_image_of_injOn
  intro a _ b _ hab
  simpa using hab

end CollatzConjecture.EpisodeStart
