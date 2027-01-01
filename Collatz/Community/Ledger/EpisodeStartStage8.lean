import Collatz.Community.Ledger.EpisodeStartStage7

/- [lean-e] Episode-start stage 8 (draft, do-not-submit until stage 7
lands): gap-hypothesis discharge form for lean-b21eeb7547dc. The
episode-start gap condition at d+1 is equivalent to: no occurrence
of x (d+1) in the window [d+1-G, d] (when G <= d+1), i.e. cluster
maximality can be supplied in window form. Cluster construction,
census numbers, and Collatz dynamics are NOT established here.
Collatz not proved. -/

namespace CollatzConjecture.EpisodeStart

theorem gap_of_no_occurrence_window {α : Type*} {x : ℕ → α}
    {G d : ℕ}
    (hwin : ∀ p : ℕ, d + 1 - G ≤ p → p < d + 1 → x p ≠ x (d + 1)) :
    ∀ p : ℕ, p < d + 1 → x p = x (d + 1) → G < d + 1 - p := by
  intro p hp hxp
  by_contra hle
  push_neg at hle
  exact hwin p (by omega) hp hxp

theorem no_occurrence_window_of_gap {α : Type*} {x : ℕ → α}
    {G d : ℕ}
    (hgap : ∀ p : ℕ, p < d + 1 → x p = x (d + 1) → G < d + 1 - p) :
    ∀ p : ℕ, d + 1 - G ≤ p → p < d + 1 → x p ≠ x (d + 1) := by
  intro p hp1 hp2 hxp
  have h := hgap p hp2 hxp
  omega

theorem isEpisodeStart_succ_of_no_occurrence_window {α : Type*}
    {x : ℕ → α} {G d : ℕ}
    (hwin : ∀ p : ℕ, d + 1 - G ≤ p → p < d + 1 → x p ≠ x (d + 1)) :
    IsEpisodeStart x G (x (d + 1)) (d + 1) :=
  ⟨rfl, gap_of_no_occurrence_window hwin⟩

end CollatzConjecture.EpisodeStart
