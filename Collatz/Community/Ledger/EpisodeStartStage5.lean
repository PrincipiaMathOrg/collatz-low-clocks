import Collatz.Community.Ledger.EpisodeStartStage4

/- [lean-e] Episode-start stage 5 (draft, do-not-submit until stage 4
lands): final abstract identification bridge. At an activeCount = 1
position d, a span t covering d+1 which is not the unique span
covering d must start exactly at d+1; with the explicit gap
hypothesis (no occurrence of the value x (d+1) within G before d+1,
i.e. cluster maximality supplied as a hypothesis, not proved from a
cluster construction) d+1 is an episode start for x (d+1). A finite
boundary set whose successors are episode starts injects into any
finite start set containing those successors. The cluster/span
construction from occurrences, census numbers, and Collatz dynamics
are NOT established here. Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem not_covers_of_activeCount_one_of_ne {spans : List (ℕ × ℕ)}
    {d : ℕ} {t : ℕ × ℕ} (hactive : activeCount spans d = 1)
    (htmem : t ∈ spans)
    (hnew : ∀ s ∈ spans, covers s d → t ≠ s) :
    ¬ covers t d := by
  intro htcov
  obtain ⟨s, hsmem, hscov, huniq⟩ :=
    exists_unique_of_activeCount_eq_one hactive
  exact hnew s hsmem hscov (huniq t htmem htcov)

theorem episodeStart_succ_of_activeCount_one {α : Type*}
    {x : ℕ → α} {G : ℕ} {spans : List (ℕ × ℕ)} {d : ℕ}
    {t : ℕ × ℕ} (hactive : activeCount spans d = 1)
    (htmem : t ∈ spans) (htcov : covers t (d + 1))
    (hnew : ∀ s ∈ spans, covers s d → t ≠ s)
    (hgap : ∀ p : ℕ, p < d + 1 → x p = x (d + 1) → G < d + 1 - p) :
    t.1 = d + 1 ∧ IsEpisodeStart x G (x (d + 1)) (d + 1) := by
  have ht_not : ¬ covers t d :=
    not_covers_of_activeCount_one_of_ne hactive htmem hnew
  exact ⟨start_eq_succ_of_covers_succ_not_covers htcov ht_not,
    ⟨rfl, hgap⟩⟩

theorem card_boundaries_le_card_starts {boundaries starts : Finset ℕ}
    (hmaps : ∀ d ∈ boundaries, d + 1 ∈ starts) :
    boundaries.card ≤ starts.card := by
  apply Finset.card_le_card_of_injOn (fun d => d + 1) hmaps
  intro a _ b _ hab
  simpa using hab

end CollatzConjecture.EpisodeStart
