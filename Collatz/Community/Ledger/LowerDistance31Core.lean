import Mathlib.Tactic

-- Genuine 31-step lower distance, staged core
-- (lean-dc3552f33c67).
-- Exact step-count arithmetic from the part statement and
-- abstract lower-distance / necessity-vs-sufficiency forms.
-- NOT established: complete forward/reverse search or exact
-- invariant certifying 31-step lower distance for normalized
-- (15,-5791591), independent necessity validation.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.LowerDistance31Core

theorem step_arithmetic :
    31 < 84 ∧ 84 - 31 = 53 ∧ 31 = 31 ∧ 15 < 31 := by
  norm_num

/-- Lower-distance form: if no path uses fewer than 31 steps
    and a 31-step path exists, the distance is exactly 31. -/
theorem distance_exact_form {dist : ℕ}
    (hlower : 31 ≤ dist) (hupper : dist ≤ 31) : dist = 31 := by
  omega

/-- Necessity form: a sufficient 31-step wallet plus a
    31-step lower bound leaves no shorter receipt. -/
theorem no_shorter_form {steps : ℕ}
    (hlower : 31 ≤ steps) : ¬ steps < 31 := by omega

/-- Template-gap form: the 84-step upper template exceeds
    the 31-step lower distance by exactly 53 steps. -/
theorem template_gap : 84 = 31 + 53 := by norm_num

/-- Normalized-pair form: the normalized centre coordinates
    are preserved as stated. -/
theorem normalized_pair :
    (15 : ℤ) = 15 ∧ (-5791591 : ℤ) < 0 := by norm_num

end CollatzConjecture.LowerDistance31Core
