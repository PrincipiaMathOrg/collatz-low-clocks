import Collatz.Community.Ledger.EpisodeStartStage6

/- [lean-e] Episode-start stage 7 (draft, do-not-submit until stage 6
lands): span-value identification bridge for lean-b21eeb7547dc. Under
the explicit hypothesis that every span carries the value of the
sequence at each position it covers (cluster construction supplied,
not proved), at an activeCount = 1 boundary d with x d ≠ x (d+1) any
span covering d+1 is new (differs from every span covering d), hence
with the gap hypothesis d+1 is an episode start and its span starts
exactly at d+1. Census numbers and Collatz dynamics are NOT
established here. Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem new_span_of_value_change {α : Type*} {x : ℕ → α}
    {spanValue : ℕ × ℕ → α} {spans : List (ℕ × ℕ)} {d : ℕ}
    {t : ℕ × ℕ}
    (hval : ∀ s ∈ spans, ∀ e : ℕ, covers s e → spanValue s = x e)
    (htmem : t ∈ spans) (htcov : covers t (d + 1))
    (hchange : x d ≠ x (d + 1)) :
    ∀ s ∈ spans, covers s d → t ≠ s := by
  intro s hsmem hscov hts
  apply hchange
  have h1 : spanValue s = x d := hval s hsmem d hscov
  have h2 : spanValue t = x (d + 1) := hval t htmem (d + 1) htcov
  rw [← h1, ← h2, hts]

theorem episodeStart_succ_of_activeCount_one_value_change
    {α : Type*} {x : ℕ → α} {G : ℕ}
    {spanValue : ℕ × ℕ → α} {spans : List (ℕ × ℕ)} {d : ℕ}
    {t : ℕ × ℕ}
    (hval : ∀ s ∈ spans, ∀ e : ℕ, covers s e → spanValue s = x e)
    (hactive : activeCount spans d = 1)
    (htmem : t ∈ spans) (htcov : covers t (d + 1))
    (hchange : x d ≠ x (d + 1))
    (hgap : ∀ p : ℕ, p < d + 1 → x p = x (d + 1) → G < d + 1 - p) :
    t.1 = d + 1 ∧ IsEpisodeStart x G (x (d + 1)) (d + 1) :=
  episodeStart_succ_of_activeCount_one hactive htmem htcov
    (new_span_of_value_change hval htmem htcov hchange) hgap

end CollatzConjecture.EpisodeStart
