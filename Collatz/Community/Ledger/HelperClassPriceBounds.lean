import Mathlib

/-!
Helper-class residue and price-bound assembly (exact, explicit
hypotheses).

Source part `lean-db18d0000bae`. This file proves only the exact
residue arithmetic and bound assembly behind the stated helper
classes:
* `H % 1152 = 334` lifts to exactly `334` or `1486` mod 2304, and
  `H % 1152 = 1144` lifts to exactly `1144` or `2296` mod 2304;
  the two classes are disjoint;
* price assembly: if a price function satisfies `W H ≤ 86 * H` on
  the `334` class and `W H ≤ 519 * H` on the `1144` class
  (explicit hypotheses), then on either class `W H ≤ 519 * H`,
  and the sharper `86 * H` bound holds on the `334` class;
* digit-count anchors: `163 + 84 = 247`.

NOT established here: the exact `ThreeHeightSixRank.W` price, the
`c ≤ 86` / `c ≤ 519` bounds themselves, Safe/slope conditions, or
the chain through Cheap7/Height6, CompanionSeven, DeepShift,
AllRowsDrop, HeightFourNine, HeightFourTransfer, SharedEndpoint,
residueRank. Neither open Collatz step (`noDivergentOrbit`,
`noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.HelperClassPriceBounds

/-- `334 mod 1152` lifts to exactly `334` and `1486` mod 2304. -/
theorem class334_lifts (H : ℕ) :
    H % 1152 = 334 ↔ H % 2304 = 334 ∨ H % 2304 = 1486 := by
  omega

/-- `1144 mod 1152` lifts to exactly `1144` and `2296` mod 2304. -/
theorem class1144_lifts (H : ℕ) :
    H % 1152 = 1144 ↔ H % 2304 = 1144 ∨ H % 2304 = 2296 := by
  omega

/-- The two helper classes are disjoint. -/
theorem classes_disjoint (H : ℕ) :
    ¬ (H % 1152 = 334 ∧ H % 1152 = 1144) := by
  omega

/-- Price assembly from the stated per-class bound hypotheses. -/
theorem price_le_of_classes {W : ℕ → ℕ} {H : ℕ}
    (h334 : H % 1152 = 334 → W H ≤ 86 * H)
    (h1144 : H % 1152 = 1144 → W H ≤ 519 * H)
    (hclass : H % 1152 = 334 ∨ H % 1152 = 1144) :
    W H ≤ 519 * H := by
  rcases hclass with h | h
  · exact le_trans (h334 h) (by omega)
  · exact h1144 h

/-- Digit-count anchor. -/
theorem digit_total : 163 + 84 = 247 := by norm_num

end CollatzConjecture.HelperClassPriceBounds
