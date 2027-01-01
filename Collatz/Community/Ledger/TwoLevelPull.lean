import Mathlib

/-!
# Two-level cycles: pulling a zero back to just after the preceding cut (part 29, §2, G step)

In n-87a4d9ef0f the G step takes `G_{-2} = 0` and pulls the zero backwards in travel order: at a
date that is not a cut, a zero after the step forces a zero before it (bounded forcing). It stops
just after the first preceding cut date. `pull_to_cut` states this for any sequence
`e : ℕ → ℤ` and any set of cut dates: if `e c = 0` and some cut date `d < c` exists, then the
last cut date `d' ∈ [d, c)` has `e (d' + 1) = 0`, and no date strictly between `d'` and `c` is a
cut. The case split on which cut `d'` is (`-3` or `-1`) is the remaining, cycle-specific part.
-/

namespace CollatzConjecture.TwoLevelPull

open Finset

theorem zero_back {e : ℕ → ℤ} {cut : ℕ → Prop}
    (hpull : ∀ t, ¬ cut t → e (t + 1) = 0 → e t = 0) {d' c : ℕ}
    (hnc : ∀ t, d' < t → t < c → ¬ cut t) (hc : e c = 0) :
    ∀ n t, t + n = c → d' < t → e t = 0 := by
  intro n
  induction n with
  | zero =>
    intro t ht _
    have htc : t = c := by omega
    rw [htc]; exact hc
  | succ n ih =>
    intro t ht hd
    have h1 : e (t + 1) = 0 := ih (t + 1) (by omega) (by omega)
    exact hpull t (hnc t hd (by omega)) h1

theorem pull_to_cut {e : ℕ → ℤ} {cut : ℕ → Prop} [DecidablePred cut]
    (hpull : ∀ t, ¬ cut t → e (t + 1) = 0 → e t = 0) {d c : ℕ} (hdc : d < c) (hd : cut d)
    (hc : e c = 0) :
    ∃ d', d ≤ d' ∧ d' < c ∧ cut d' ∧ e (d' + 1) = 0 ∧ ∀ t, d' < t → t < c → ¬ cut t := by
  set A := (Ico d c).filter cut with hA
  have hne : A.Nonempty := ⟨d, by simp [hA, hdc, hd]⟩
  set d' := A.max' hne with hd'
  have hmem : d' ∈ A := A.max'_mem hne
  simp only [hA, mem_filter, mem_Ico] at hmem
  have hnc : ∀ t, d' < t → t < c → ¬ cut t := by
    intro t h1 h2 hct
    have : t ∈ A := by simp only [hA, mem_filter, mem_Ico]; exact ⟨⟨by omega, h2⟩, hct⟩
    have := A.le_max' t this
    omega
  refine ⟨d', hmem.1.1, hmem.1.2, hmem.2, ?_, hnc⟩
  exact zero_back hpull hnc hc (c - (d' + 1)) (d' + 1) (by omega) (by omega)

end CollatzConjecture.TwoLevelPull
