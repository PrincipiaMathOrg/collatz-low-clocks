import Collatz.Community.Ledger.EpisodeStartStage1

/- [lean-e] Active1-boundary = episode-start, stage 2 (draft,
do-not-submit until stage 1 lands): episode-start definition for a
sequence x : ℕ → α with gap parameter G (d is an episode start for
value v when x d = v and no earlier occurrence of v lies within G),
its basic characterizations, and the abstract counting wrapper:
boundaries injecting into a finite span set are at most as numerous
as the spans. That active(d) = 1 boundaries inject into episode spans
(the cluster/span construction), census numbers, and Collatz dynamics
are NOT established here. Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

def IsEpisodeStart {α : Type*} (x : ℕ → α) (G : ℕ) (v : α) (d : ℕ) :
    Prop :=
  x d = v ∧ ∀ p : ℕ, p < d → x p = v → G < d - p

theorem isEpisodeStart_iff {α : Type*} (x : ℕ → α) (G : ℕ) (v : α)
    (d : ℕ) :
    IsEpisodeStart x G v d ↔
      x d = v ∧ ∀ p : ℕ, x p = v → d ≤ p ∨ G < d - p := by
  constructor
  · rintro ⟨hd, hprev⟩
    refine ⟨hd, fun p hp => ?_⟩
    by_cases hpd : p < d
    · exact Or.inr (hprev p hpd hp)
    · exact Or.inl (le_of_not_gt hpd)
  · rintro ⟨hd, hprev⟩
    refine ⟨hd, fun p hpd hp => ?_⟩
    rcases hprev p hp with h | h
    · omega
    · exact h

theorem not_isEpisodeStart_of_near_prev {α : Type*} (x : ℕ → α)
    (G : ℕ) {v : α} {p d : ℕ} (hpd : p < d) (hp : x p = v)
    (hnear : d - p ≤ G) :
    ¬ IsEpisodeStart x G v d := by
  rintro ⟨-, hprev⟩
  have := hprev p hpd hp
  omega

theorem isEpisodeStart_zero {α : Type*} (x : ℕ → α) (G : ℕ) :
    IsEpisodeStart x G (x 0) 0 := by
  refine ⟨rfl, fun p hp => ?_⟩
  omega

/-- Counting wrapper: a finite boundary set injecting into a finite
span set has cardinality at most the number of spans. -/
theorem card_boundaries_le_card_spans {boundaries : Finset ℕ}
    {spans : Finset (ℕ × ℕ)} {f : ℕ → ℕ × ℕ}
    (hmaps : ∀ d ∈ boundaries, f d ∈ spans)
    (hinj : Set.InjOn f boundaries) :
    boundaries.card ≤ spans.card :=
  Finset.card_le_card_of_injOn f hmaps hinj

end CollatzConjecture.EpisodeStart
