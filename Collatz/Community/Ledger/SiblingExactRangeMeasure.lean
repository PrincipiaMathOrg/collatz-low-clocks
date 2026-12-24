import Mathlib
import Collatz.Community.Ledger.SiblingExactRange
import Collatz.Community.Ledger.LagariasJoin

/-!
# Sibling exact range: stated-hypothesis form and measure-conditional form

Part `lean-8eaeda49c85e`.  The landed assembly
`SiblingExactRange.exact_range` proves `-wminus ≤ w ≤ wplus` for a
`SiblingClockParametric.SiblingClockTuple P h m d p q B w`, `P ≥ 8`,
conditional on the corrected gap hypotheses with domain `2 ≤ a`:

* `(Hpos) : ∀ a t, 2 ≤ a → a ≠ 3 → a ≠ 5 → 3^a < 2^t →
    416 * 3^a < 171 * (2^t - 3^a) * 2^a`, and
* `(Hneg) : ∀ a t, 2 ≤ a → a ≠ 2 → a ≠ 3 → a ≠ 4 → 2^t < 3^a →
    272 * 3^a < 45 * (3^a - 2^t) * 2^a`,

where `wplus = (19 * 2^(P-3) + 229) / 13` and
`wminus = (5 * 2^(P-2) + 55) / 17` (natural division).

This file records two corollaries.

1. `exact_range_stated`: the form asked for in this part, whose
   hypotheses omit the `2 ≤ a` domain.  Those stated hypotheses are
   stronger, so they restrict to the corrected form and the landed
   assembly applies.  (As written they are in fact vacuous: `(Hpos)`
   fails at `a = 1, t = 2` since `416 * 3 = 1248` is not
   `< 171 * 1 * 2 = 342`, and `(Hneg)` fails at `a = 1, t = 1` since
   `272 * 3 = 816` is not `< 45 * 1 * 2 = 90`.  The corrected
   `2 ≤ a` form above is the meaningful hypothesis.)

2. `exact_range_measure`: composing the landed assembly with
   `LagariasJoin.hpos` / `LagariasJoin.hneg` gives the same range
   conditional only on the two explicit measure integer hypotheses
   for `a ≥ 126` stated there.  The measure hypotheses are not
   proved here.

Numeric instances at `P = 11` (`-153 ≤ w ≤ 391`) and `P = 12`
(`-304 ≤ w ≤ 765`) under the measure hypotheses are included.
No Step / S-membership claim; the clock-to-Step bridge remains open.
-/

namespace SiblingExactRangeMeasure

open SiblingClockParametric

/-- The exact range in the form stated in part `lean-8eaeda49c85e`:
conditional only on `(Hpos)` / `(Hneg)` without an `a ≥ 2` domain.
These restrict to the corrected hypotheses of the landed
`SiblingExactRange.exact_range`. -/
theorem exact_range_stated (P h m d p q : ℕ) (B w : ℤ) (hP : 8 ≤ P)
    (htuple : SiblingClockTuple P h m d p q B w)
    (Hpos : ∀ a t : ℕ, a ≠ 3 → a ≠ 5 → 3 ^ a < 2 ^ t →
      416 * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a)
    (Hneg : ∀ a t : ℕ, a ≠ 2 → a ≠ 3 → a ≠ 4 → 2 ^ t < 3 ^ a →
      272 * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w ∧
      w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) :=
  SiblingExactRange.exact_range P h m d p q B w hP htuple
    (fun a t _ h3 h5 h => Hpos a t h3 h5 h)
    (fun a t _ h2 h3 h4 h => Hneg a t h2 h3 h4 h)

/-- The exact range conditional only on the two explicit measure
integer hypotheses for `a ≥ 126` (as in `LagariasJoin.hpos` /
`LagariasJoin.hneg`).  The measure hypotheses are not proved here. -/
theorem exact_range_measure (P h m d p q : ℕ) (B w : ℤ) (hP : 8 ≤ P)
    (htuple : SiblingClockTuple P h m d p q B w)
    (hmeas_pos : ∀ a t : ℕ, 126 ≤ a → 3 ^ a < 2 ^ t →
      3 ^ a < 19660800 * a ^ 14 * (2 ^ t - 3 ^ a))
    (hmeas_neg : ∀ a t : ℕ, 126 ≤ a → 2 ^ t < 3 ^ a →
      3 ^ a < 2 * 19660800 * a ^ 14 * (3 ^ a - 2 ^ t)) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w ∧
      w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) :=
  SiblingExactRange.exact_range P h m d p q B w hP htuple
    (fun a t ha2 h3 h5 h => LagariasJoin.hpos hmeas_pos ha2 h3 h5 h)
    (fun a t ha2 h2 h3 h4 h => LagariasJoin.hneg hmeas_neg ha2 h2 h3 h4 h)

/-- Numeric instance `P = 11`: `-153 ≤ w ≤ 391`, conditional only on
the measure hypotheses. -/
theorem exact_range_measure_P11 (h m d p q : ℕ) (B w : ℤ)
    (htuple : SiblingClockTuple 11 h m d p q B w)
    (hmeas_pos : ∀ a t : ℕ, 126 ≤ a → 3 ^ a < 2 ^ t →
      3 ^ a < 19660800 * a ^ 14 * (2 ^ t - 3 ^ a))
    (hmeas_neg : ∀ a t : ℕ, 126 ≤ a → 2 ^ t < 3 ^ a →
      3 ^ a < 2 * 19660800 * a ^ 14 * (3 ^ a - 2 ^ t)) :
    -153 ≤ w ∧ w ≤ 391 := by
  have h := exact_range_measure 11 h m d p q B w (by norm_num) htuple
    hmeas_pos hmeas_neg
  norm_num at h
  exact h

/-- Numeric instance `P = 12`: `-304 ≤ w ≤ 765`, conditional only on
the measure hypotheses. -/
theorem exact_range_measure_P12 (h m d p q : ℕ) (B w : ℤ)
    (htuple : SiblingClockTuple 12 h m d p q B w)
    (hmeas_pos : ∀ a t : ℕ, 126 ≤ a → 3 ^ a < 2 ^ t →
      3 ^ a < 19660800 * a ^ 14 * (2 ^ t - 3 ^ a))
    (hmeas_neg : ∀ a t : ℕ, 126 ≤ a → 2 ^ t < 3 ^ a →
      3 ^ a < 2 * 19660800 * a ^ 14 * (3 ^ a - 2 ^ t)) :
    -304 ≤ w ∧ w ≤ 765 := by
  have h := exact_range_measure 12 h m d p q B w (by norm_num) htuple
    hmeas_pos hmeas_neg
  norm_num at h
  exact h

end SiblingExactRangeMeasure
