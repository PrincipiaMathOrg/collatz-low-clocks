import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- Alpha/beta affordability equivalence (lean-7168cc2009fc).

   Formalization of tcejvan19's explicit rational criterion, not a new
   mechanism.  For positive buyer/helper scales `B` and `c`, put
   `alpha = previous c / c` and `beta = previous B / B`.  Then the
   previous-rank comparison `previous c < previous B` is exactly
   `alpha / beta < B / c`, provided `previous B > 0`.

   This is only the price-comparison algebra.  Identifying `previous`
   with a landed rank, exhibiting a helper/contact, and composing with
   Supports/Remaining at an actual buyer are explicit external links.
   No callback is discharged. -/

namespace AlphaBetaAffordability

/-- The coefficient of a previous-rank value relative to its own scale. -/
def coeff (previousValue scale : ℚ) : ℚ :=
  previousValue / scale

theorem coeff_pos {previousValue scale : ℚ}
    (hprevious : 0 < previousValue) (hscale : 0 < scale) :
    0 < coeff previousValue scale := by
  unfold coeff
  exact div_pos hprevious hscale

theorem coeff_nonneg {previousValue scale : ℚ}
    (hprevious : 0 ≤ previousValue) (hscale : 0 < scale) :
    0 ≤ coeff previousValue scale := by
  unfold coeff
  exact div_nonneg hprevious (le_of_lt hscale)

/-- The alpha/beta ratio in cross-multiplied form. -/
theorem coeff_ratio_eq {previousC previousB c B : ℚ}
    (hc : c ≠ 0) (hB : B ≠ 0) (hpreviousB : previousB ≠ 0) :
    coeff previousC c / coeff previousB B =
      (previousC * B) / (c * previousB) := by
  unfold coeff
  field_simp

/-- Main criterion: previous-rank affordability is exactly the
alpha/beta ratio lying below the scale ratio `B / c`. -/
theorem affordable_iff {previousC previousB c B : ℚ}
    (hc : 0 < c) (hB : 0 < B) (hpreviousB : 0 < previousB) :
    previousC < previousB ↔
      coeff previousC c / coeff previousB B < B / c := by
  rw [coeff_ratio_eq (ne_of_gt hc) (ne_of_gt hB) (ne_of_gt hpreviousB),
    div_lt_div_iff₀ (mul_pos hc hpreviousB) hc]
  have hBc : 0 < B * c := mul_pos hB hc
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_right h hBc
    nlinarith [hmul]
  · intro h
    by_contra hnot
    push Not at hnot
    have hmul := mul_le_mul_of_nonneg_right hnot (le_of_lt hBc)
    nlinarith [hmul]

/-- Equality version: the two previous values agree exactly when the
alpha/beta ratio equals the scale ratio. -/
theorem eq_iff {previousC previousB c B : ℚ}
    (hc : 0 < c) (hB : 0 < B) (hpreviousB : 0 < previousB) :
    previousC = previousB ↔
      coeff previousC c / coeff previousB B = B / c := by
  rw [coeff_ratio_eq (ne_of_gt hc) (ne_of_gt hB) (ne_of_gt hpreviousB),
    div_eq_div_iff (ne_of_gt (mul_pos hc hpreviousB)) (ne_of_gt hc)]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    have hBc : (0 : ℚ) < B * c := mul_pos hB hc
    have hmul : previousC * (B * c) = previousB * (B * c) := by
      nlinarith [h]
    exact mul_right_cancel₀ (ne_of_gt hBc) hmul

/-- Non-affordability is the complementary closed half-line. -/
theorem not_affordable_iff {previousC previousB c B : ℚ}
    (hc : 0 < c) (hB : 0 < B) (hpreviousB : 0 < previousB) :
    ¬ previousC < previousB ↔
      B / c ≤ coeff previousC c / coeff previousB B := by
  rw [affordable_iff hc hB hpreviousB]
  exact not_lt

/-- Multiplying both a previous value and its scale by the same nonzero
factor does not change its coefficient. -/
theorem coeff_scale {k previousValue scale : ℚ}
    (hk : k ≠ 0) (hscale : scale ≠ 0) :
    coeff (k * previousValue) (k * scale) = coeff previousValue scale := by
  unfold coeff
  field_simp

/-- For a fixed positive scale, the coefficient is strictly monotone in
the previous value. -/
theorem coeff_lt_coeff_iff {previousC previousB c : ℚ} (hc : 0 < c) :
    coeff previousC c < coeff previousB c ↔ previousC < previousB := by
  unfold coeff
  exact div_lt_div_iff_of_pos_right hc

/-- A coefficient-ratio bound of `1` is sufficient when the helper scale
is strictly below the buyer scale.  It is not asserted to be necessary:
the sharp threshold is `B / c`, by `affordable_iff`. -/
theorem affordable_of_ratio_le_one {previousC previousB c B : ℚ}
    (hc : 0 < c) (hB : 0 < B) (hpreviousB : 0 < previousB)
    (hscale : c < B)
    (hratio : coeff previousC c / coeff previousB B ≤ 1) :
    previousC < previousB := by
  rw [affordable_iff hc hB hpreviousB]
  have hone : (1 : ℚ) < B / c := by
    rw [lt_div_iff₀ hc]
    simpa using hscale
  exact lt_of_le_of_lt hratio hone

/-- Conversely, affordability plus `c ≤ B` does not force the ratio below
`1`; the exact allowance is the factor `B / c`.  This is the sharp
threshold form of `affordable_iff`. -/
theorem ratio_lt_scale_ratio_of_affordable {previousC previousB c B : ℚ}
    (hc : 0 < c) (hB : 0 < B) (hpreviousB : 0 < previousB)
    (h : previousC < previousB) :
    coeff previousC c / coeff previousB B < B / c :=
  (affordable_iff hc hB hpreviousB).mp h

#print axioms coeff_pos
#print axioms coeff_nonneg
#print axioms coeff_ratio_eq
#print axioms affordable_iff
#print axioms eq_iff
#print axioms not_affordable_iff
#print axioms coeff_scale
#print axioms coeff_lt_coeff_iff
#print axioms affordable_of_ratio_le_one
#print axioms ratio_lt_scale_ratio_of_affordable

end AlphaBetaAffordability
