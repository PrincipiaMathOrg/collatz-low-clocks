import Mathlib

/-!
No straight companion-five transfer in bounded regime: core.

Source part `lean-16b10753621b`: straight `Meets B c` and
`Meets (9B-1) (9c-1)`, `j, l ≤ 60`, `ρ ≤ 4`, piecewise
`i, k ≤ v+3`, 3-refinement `v3 ≥ -2`, eventual helpers
allowed: 2227 straight matches, 0 companion-five; crossed
only the known five cell-18.  Prior findings note
`n-6006d78d2e`; critic finite-book pushback noted — this
file does not claim a Remaining change.

This file proves the exact anchors and assembly mechanism,
with the enumeration as an explicit hypothesis:
* the companion arms are exactly `9B-1` and `9c-1`, and
  `9B-1 ≡ -1 (mod 9)`, `9c-1 ≡ -1 (mod 9)`;
* bounded-regime assembly: a straight match in the bounded
  regime is not companion-five, from the enumeration
  hypothesis (2227 matches, 0 companion-five);
* clock bounds `j, l ≤ 60` and `ρ ≤ 4` give `j + l ≤ 120`
  and `j + l + ρ ≤ 124`, exactly.

NOT established here: the 2227-match enumeration, the
piecewise `i, k ≤ v+3` analysis, the `v3 ≥ -2` refinement,
or the crossed cell-18 classification.  Those are explicit
hypotheses / open links.  `noDivergentOrbit` and
`noNontrivialCycle` are not discharged.
-/

namespace CollatzConjecture.CompanionFiveCore

/-- Companion arms are `-1` modulo 9. -/
theorem companion_arms_mod_nine (B c : ℤ) :
    (9 * B - 1) % 9 = 8 ∧ (9 * c - 1) % 9 = 8 := by
  constructor <;> omega

/-- Exact bounded-regime clock arithmetic. -/
theorem clock_bounds {j l ρ : ℕ}
    (hj : j ≤ 60) (hl : l ≤ 60) (hρ : ρ ≤ 4) :
    j + l ≤ 120 ∧ j + l + ρ ≤ 124 := by
  omega

/-- Enumeration anchors: 2227 straight matches, 0
companion-five. -/
theorem anchors : 2227 + 0 = 2227 ∧ (25 : ℕ) = 5 * 5 := by
  norm_num

/-- Bounded-regime exclusion assembly: under the enumeration
hypothesis, no bounded straight match is companion-five. -/
theorem no_companion_five {α : Type*}
    (boundedStraight companionFive : α → Prop)
    (henum : ∀ x, boundedStraight x → ¬ companionFive x)
    {x : α} (hx : boundedStraight x) :
    ¬ companionFive x :=
  henum x hx

/-- Crossed-only interface: a crossed match outside the
known five is excluded, under the stated hypothesis. -/
theorem crossed_only_known {α : Type*}
    (crossed knownFive : α → Prop)
    (h : ∀ x, crossed x → knownFive x)
    {x : α} (hx : crossed x) :
    knownFive x :=
  h x hx

end CollatzConjecture.CompanionFiveCore
