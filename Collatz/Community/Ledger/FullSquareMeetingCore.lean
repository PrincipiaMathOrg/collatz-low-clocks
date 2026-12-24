import Mathlib

/-!
Zero-exception unique full-square meetings: assembly core.

Source part `lean-41d3b097c183`: upgrade cofinal
PhysicalRectangleTransfer and both ray specializations to
every point of both original 1156 rays; for `i, k ≤ N`,
equality iff `i = k = N`; analytic proof for `j ≥ 96`,
finite checks below `j = 96` including seven impossible
coarse roots.

This file proves the assembly from those two regimes as
explicit hypotheses:
* regime split: every `j` is either `j < 96` (finite regime)
  or `96 ≤ j` (analytic regime), with no gap;
* uniqueness assembly: if in each regime every meeting with
  `i, k ≤ N` forces `i = N ∧ k = N`, then globally the only
  meeting in the square is the corner `(N, N)` — zero
  exceptions;
* the corner meeting itself, given the diagonal value
  agreement hypothesis;
* off-corner exclusion: meetings with `i < N` or `k < N`
  (within the square) are impossible;
* both-rays version: the same conclusion for two meeting
  predicates satisfying the regime hypotheses;
* seven-root counting: a set of at most seven coarse roots
  each excluded gives no coarse root at all.

NOT established here: PhysicalRectangleTransfer, the ray
specializations, the analytic `j ≥ 96` proof, the finite
checks below 96, or the seven-root exclusion. Those are
explicit hypotheses. Neither open Collatz step is discharged.
-/

namespace CollatzConjecture.FullSquareMeetingCore

/-- Regime split at 96 with no gap. -/
theorem regime_split (j : ℕ) : j < 96 ∨ 96 ≤ j := by omega

/-- Uniqueness assembly from the two regimes. -/
theorem unique_corner_meeting {Meet : ℕ → ℕ → ℕ → Prop} {N : ℕ}
    (hfin : ∀ j i k : ℕ, j < 96 → i ≤ N → k ≤ N → Meet j i k →
      i = N ∧ k = N)
    (hana : ∀ j i k : ℕ, 96 ≤ j → i ≤ N → k ≤ N → Meet j i k →
      i = N ∧ k = N)
    {j i k : ℕ} (hi : i ≤ N) (hk : k ≤ N) (h : Meet j i k) :
    i = N ∧ k = N := by
  rcases regime_split j with hj | hj
  · exact hfin j i k hj hi hk h
  · exact hana j i k hj hi hk h

/-- Off-corner meetings in the square are impossible. -/
theorem no_off_corner {Meet : ℕ → ℕ → ℕ → Prop} {N : ℕ}
    (hfin : ∀ j i k : ℕ, j < 96 → i ≤ N → k ≤ N → Meet j i k →
      i = N ∧ k = N)
    (hana : ∀ j i k : ℕ, 96 ≤ j → i ≤ N → k ≤ N → Meet j i k →
      i = N ∧ k = N)
    {j i k : ℕ} (hi : i ≤ N) (hk : k ≤ N)
    (hoff : i < N ∨ k < N) : ¬ Meet j i k := by
  intro h
  obtain ⟨hiN, hkN⟩ := unique_corner_meeting hfin hana hi hk h
  rcases hoff with hlt | hlt <;> omega

/-- Equality characterization: meeting iff corner, given the
corner meeting hypothesis. -/
theorem meeting_iff_corner {Meet : ℕ → ℕ → ℕ → Prop} {N j : ℕ}
    (hfin : ∀ j i k : ℕ, j < 96 → i ≤ N → k ≤ N → Meet j i k →
      i = N ∧ k = N)
    (hana : ∀ j i k : ℕ, 96 ≤ j → i ≤ N → k ≤ N → Meet j i k →
      i = N ∧ k = N)
    (hcorner : Meet j N N)
    {i k : ℕ} (hi : i ≤ N) (hk : k ≤ N) :
    Meet j i k ↔ i = N ∧ k = N := by
  constructor
  · exact fun h => unique_corner_meeting hfin hana hi hk h
  · rintro ⟨rfl, rfl⟩
    exact hcorner

/-- Both rays: two meeting predicates each get the unique
corner conclusion. -/
theorem both_rays_unique {Meet₁ Meet₂ : ℕ → ℕ → ℕ → Prop} {N : ℕ}
    (h₁ : ∀ j i k : ℕ, i ≤ N → k ≤ N → Meet₁ j i k →
      i = N ∧ k = N)
    (h₂ : ∀ j i k : ℕ, i ≤ N → k ≤ N → Meet₂ j i k →
      i = N ∧ k = N)
    {j i k : ℕ} (hi : i ≤ N) (hk : k ≤ N) :
    (Meet₁ j i k → i = N ∧ k = N) ∧
      (Meet₂ j i k → i = N ∧ k = N) :=
  ⟨fun h => h₁ j i k hi hk h, fun h => h₂ j i k hi hk h⟩

/-- Seven excluded coarse roots leave no coarse root. -/
theorem no_coarse_root {Root : ℕ → Prop} {s : Finset ℕ}
    (hcard : s.card ≤ 7) (hmem : ∀ r, Root r → r ∈ s)
    (hexcl : ∀ r ∈ s, ¬ Root r) (r : ℕ) : ¬ Root r := by
  intro hr
  exact hexcl r (hmem r hr) hr

/-- Square size arithmetic: the square `[0, N] × [0, N]` has
exactly one corner meeting position. -/
theorem corner_unique_pair {N i k i' k' : ℕ}
    (h : i = N ∧ k = N) (h' : i' = N ∧ k' = N) :
    i = i' ∧ k = k' := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨rfl, rfl⟩

end CollatzConjecture.FullSquareMeetingCore
