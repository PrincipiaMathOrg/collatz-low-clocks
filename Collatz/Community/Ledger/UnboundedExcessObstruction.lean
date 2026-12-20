import Mathlib

/-! Unbounded excess obstruction core (delegate
lean-3f4561c24b7c).

Fallback form per the goal: the countable-compact containment
and density-avoidance logical core, with remaining inputs
stated precisely as explicit hypotheses.

* `countable_null`: a countable set `F ⊆ ℝ` is Lebesgue-null.
* `exists_excess`: if bounded excess `c l ≤ l * α + C` would
  force the fractional part `Int.fract (l * α)` into the fixed
  countable set `F` (containment of normalized differences),
  and Kronecker density supplies some `l ≥ 1` with
  `Int.fract (l * α) ∉ F` (density avoidance), then excess is
  unbounded: `∃ l ≥ 1, l * α + C < c l`. Applied with
  `α = log 3 / log 2` this is the stated `c(l) > l*log2(3)+C`.

Owed inputs, explicit hypotheses only: definition of `c(l)`
via same-shape words and normalized differences divisible by
`3^l` (n-cc32c4227f), containment of normalized differences in
a fixed countable compact `F` (n-b4bf689f1c Lemmas 1-2), the
link from bounded excess to `Int.fract (l * α) ∈ F`, and
Kronecker density avoidance. Nothing here proves the
obstruction for the concrete `c(l)` or Collatz. -/

namespace CollatzConjecture.UnboundedExcessObstruction

open MeasureTheory

/-- A countable set of reals is Lebesgue-null. -/
theorem countable_null {F : Set ℝ} (hF : F.Countable) :
    volume F = 0 :=
  hF.measure_zero volume

/-- Density avoidance from countability: a countable `F`
cannot contain every fractional part in an interval of
positive length; in particular some point of `(0,1)` avoids
`F`. (The Kronecker input upgrades this to `Int.fract (l*α)`.) -/
theorem exists_avoiding {F : Set ℝ} (hF : F.Countable) :
    ∃ y : ℝ, 0 < y ∧ y < 1 ∧ y ∉ F := by
  by_contra h
  push_neg at h
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ F := by
    intro y hy
    exact h y hy.1 hy.2
  have hmeas : volume (Set.Ioo (0 : ℝ) 1) ≤ volume F :=
    measure_mono hsub
  rw [countable_null hF] at hmeas
  simp at hmeas

/-- **Unbounded excess core.** Containment (bounded excess
forces `Int.fract (l * α) ∈ F`) plus density avoidance
(some `l ≥ 1` with `Int.fract (l * α) ∉ F`) gives
`∃ l ≥ 1, l * α + C < c l`. -/
theorem exists_excess {c : ℕ → ℝ} {α C : ℝ} {F : Set ℝ}
    (hcontain : ∀ l : ℕ, 1 ≤ l → c l ≤ l * α + C →
      Int.fract (l * α) ∈ F)
    (havoid : ∃ l : ℕ, 1 ≤ l ∧ Int.fract (l * α) ∉ F) :
    ∃ l : ℕ, 1 ≤ l ∧ l * α + C < c l := by
  obtain ⟨l, hl, hnot⟩ := havoid
  refine ⟨l, hl, ?_⟩
  by_contra hle
  push_neg at hle
  exact hnot (hcontain l hl hle)

/-- Contrapositive: if excess is bounded by `C` at every
`l ≥ 1`, every fractional part `Int.fract (l * α)` lies in
`F` (given containment). -/
theorem fract_mem_of_bounded_excess {c : ℕ → ℝ} {α C : ℝ}
    {F : Set ℝ}
    (hcontain : ∀ l : ℕ, 1 ≤ l → c l ≤ l * α + C →
      Int.fract (l * α) ∈ F)
    (hbound : ∀ l : ℕ, 1 ≤ l → c l ≤ l * α + C)
    {l : ℕ} (hl : 1 ≤ l) :
    Int.fract (l * α) ∈ F :=
  hcontain l hl (hbound l hl)

end CollatzConjecture.UnboundedExcessObstruction
