import Mathlib

namespace CollatzConjecture.GradePreservationBound

/- Abstract grade-preservation bound for transported helpers. The
identification of `delta` with an actual helper-edge grade change, and
the small-offset exception, are explicit hypotheses of the caller. -/

/-- If the transported grade change is `delta = d / Q + epsilon` with a
small offset `|epsilon| ≤ e`, then `delta` lies within `e` of `d / Q`. -/
theorem delta_close {d Q epsilon e : ℝ} (hQ : Q ≠ 0)
    (he : |epsilon| ≤ e) :
    |(d / Q + epsilon) - d / Q| ≤ e := by
  have : (d / Q + epsilon) - d / Q = epsilon := by ring
  rw [this]
  exact he

/-- Grade preservation across a cut: if the unperturbed grade `d / Q`
clears a threshold `t` by more than the offset bound `e`, the transported
grade `d / Q + epsilon` still clears `t`. -/
theorem grade_preserved_above {d Q epsilon e t : ℝ}
    (he : |epsilon| ≤ e) (hgap : t + e < d / Q) :
    t < d / Q + epsilon := by
  have h1 : -e ≤ epsilon := by
    have := neg_abs_le epsilon
    linarith [abs_le.mp he]
  linarith

/-- Dual: if `d / Q` is below a threshold `t` by more than the offset
bound, the transported grade stays below `t`. -/
theorem grade_preserved_below {d Q epsilon e t : ℝ}
    (he : |epsilon| ≤ e) (hgap : d / Q + e < t) :
    d / Q + epsilon < t := by
  have h1 : epsilon ≤ e := le_trans (le_abs_self epsilon) he
  linarith

/-- Sign preservation: a positive grade margin larger than the offset
bound keeps the transported grade change positive. -/
theorem delta_pos {d Q epsilon e : ℝ}
    (he : |epsilon| ≤ e) (hgap : e < d / Q) :
    0 < d / Q + epsilon :=
  grade_preserved_above he (by linarith)

/-- The exceptional window is exactly the offset band: if the
transported grade crosses the threshold while `d / Q` does not clear it
by `e`, then `d / Q` lies within `e` above the threshold. -/
theorem crossing_implies_small_offset {d Q epsilon e t : ℝ}
    (he : |epsilon| ≤ e) (hcross : d / Q + epsilon ≤ t)
    (habove : t < d / Q) :
    d / Q ≤ t + e := by
  have h1 : -e ≤ epsilon := by
    have := neg_abs_le epsilon
    linarith [abs_le.mp he]
  linarith

/-- Scaling in `Q`: doubling the denominator halves the main term. -/
theorem main_term_halves {d Q : ℝ} (hQ : Q ≠ 0) :
    d / (2 * Q) = (d / Q) / 2 := by
  field_simp

end CollatzConjecture.GradePreservationBound
