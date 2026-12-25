import Mathlib

/-!
PowerThreadPair.Marked forces a nonreaching owner arm: core.

Source part `lean-f4cbc61a02bb`: donor `c* = 1460530` with
`c* % 2304 = 2098`, `c* % 9437184 ≠ 6010930`, giving
`old c* = c*`; for the 634 owners `p ≤ c*`: 375 equal-time
merges and non-Floor kept price `≥ 2^65` for the rest.
Conclusion shape: `∃ h, h % 8 = 7 ∧ parent h ≤ 5*b ∧
(¬ ReachesOne (parent h) ∨ ¬ ReachesOne (9*parent h - 1))`.

This file proves the exact donor anchors and the logical
assembly mechanism, with identifications as hypotheses:
* `1460530 % 2304 = 2098` and `1460530 % 9437184 = 1460530
  ≠ 6010930`, exactly;
* `375 + 259 = 634` owner split arithmetic;
* nonreach assembly: if both arms reaching 1 would force
  Paid, and Paid is excluded, then at least one arm does
  not reach 1 — the exact disjunction mechanism;
* price floor: kept price `≥ 2^65` exceeds any budget
  `< 2^65`.

NOT established here: `PowerThreadPair.Marked` unfolding,
`JointInterior.Donors c*`, `old c* = c*`, the 375 merges,
the `2^65` price bound, or `parent h ≤ 5*b`.  Those are
explicit hypotheses / open links.  `noDivergentOrbit` and
`noNontrivialCycle` are not discharged.
-/

namespace CollatzConjecture.MarkedNonreachCore

/-- Exact donor anchors. -/
theorem donor_anchors :
    1460530 % 2304 = 2098 ∧
    1460530 % 9437184 = 1460530 ∧
    1460530 % 9437184 ≠ 6010930 ∧
    375 + 259 = 634 := by
  norm_num

/-- Nonreach disjunction mechanism: if both arms reaching
would force the excluded Paid, one arm does not reach. -/
theorem nonreach_disjunction {reach₁ reach₂ paid : Prop}
    (hboth : reach₁ → reach₂ → paid) (hnot : ¬ paid) :
    ¬ reach₁ ∨ ¬ reach₂ := by
  by_contra h
  push_neg at h
  exact hnot (hboth h.1 h.2)

/-- Owner-arm conclusion assembly from the stated
hypotheses. -/
theorem owner_nonreach {parent : ℕ → ℕ} {b h : ℕ}
    {reach₁ reach₂ paid : Prop}
    (hmod : h % 8 = 7) (hbound : parent h ≤ 5 * b)
    (hboth : reach₁ → reach₂ → paid) (hnot : ¬ paid) :
    ∃ h', h' % 8 = 7 ∧ parent h' ≤ 5 * b ∧
      (¬ reach₁ ∨ ¬ reach₂) :=
  ⟨h, hmod, hbound, nonreach_disjunction hboth hnot⟩

/-- Kept-price floor excludes budgets below `2^65`. -/
theorem price_floor {price budget : ℕ}
    (hprice : 2 ^ 65 ≤ price) (hbudget : budget < 2 ^ 65) :
    budget < price :=
  lt_of_lt_of_le hbudget hprice

end CollatzConjecture.MarkedNonreachCore
