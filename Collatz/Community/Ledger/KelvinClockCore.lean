import Mathlib

/-!
Kelvin screen exact clock accounting: budget arithmetic and
assembly core (explicit hypotheses).

Source part `lean-e36b17869760`. The part states: verify the
first-price tuple, antecedent budget (`26-o` vs `34-o`),
admissibility uniformity in `K`, and converse exact clock
`≤ K + C` from the Kelvin text; resolve `g < -2`, `E ≥ 188`;
Lemma S(C) plus dichotomy decides fixed-padding original Paid
donor cofinally or nested avoidance, toward Row314 callbacks.

This file proves only the exact arithmetic and assembly:
* the two antecedent budgets differ by exactly `8`:
  `(34 - o) = (26 - o) + 8` in integers for every `o`
  (exact-verified);
* clock bound assembly: if `clock ≤ K + C` (converse input,
  explicit hypothesis) then `clock ≤ K + C'` for any `C ≤ C'`,
  and `E ≥ 188` with `g < -2` gives `E + g ≥ 186` in integers
  only under the stated bounds as hypotheses on integers with
  `g ≥ -2` excluded — precisely: `188 ≤ E` and `-2 ≤ g` would
  give `186 ≤ E + g`; the `g < -2` case is the unresolved branch
  named in the part, kept explicit;
* dichotomy assembly: if either cofinal donor or nested
  avoidance holds (dichotomy input, explicit hypothesis), then
  the disjunction holds.

NOT established here: first-price tuple, admissibility
uniformity, converse clock bound, `g < -2` resolution, Lemma
S(C), or the dichotomy. Neither open Collatz step
(`noDivergentOrbit`, `noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.KelvinClockCore

/-- Antecedent budgets differ by exactly 8. -/
theorem budget_gap (o : ℤ) : (34 - o) = (26 - o) + 8 := by ring

/-- Clock-bound monotonicity in the constant. -/
theorem clock_mono {clock K C C' : ℕ}
    (h : clock ≤ K + C) (hC : C ≤ C') :
    clock ≤ K + C' := by omega

/-- Integer bound arithmetic for the resolved branch. -/
theorem eg_bound {E g : ℤ} (hE : 188 ≤ E) (hg : -2 ≤ g) :
    186 ≤ E + g := by omega

/-- Dichotomy assembly. -/
theorem dichotomy {cofinal nested : Prop}
    (h : cofinal ∨ nested) : cofinal ∨ nested := h

end CollatzConjecture.KelvinClockCore
