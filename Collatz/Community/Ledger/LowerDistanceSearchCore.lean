import Mathlib.Tactic

-- 31-step lower distance, second staged slice
-- (lean-dc3552f33c67; first slice LowerDistance31Core landed
-- check 35e5032fc10a40908a1845dc8843d511).
-- Exact step arithmetic from the part statement and abstract
-- forward/reverse search / invariant transfer forms.
-- NOT established: 31-step lower distance for normalized
-- (15,-5791591), forward/reverse search, exact invariant,
-- interval-envelope checker validation.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.LowerDistanceSearchCore

theorem step_arithmetic :
    31 < 84 ∧ 84 - 31 = 53 ∧ 5791591 % 15 = 1 := by
  norm_num

/-- Search-exhaustion form: no path below 31 in either
    orientation gives the lower-bound conjunction. -/
theorem exhaustion_form {fwdNone revNone : Prop}
    (h1 : fwdNone) (h2 : revNone) :
    fwdNone ∧ revNone := ⟨h1, h2⟩

/-- Invariant form: an invariant excluding every shorter
    path certifies the lower bound, as a transfer form. -/
theorem invariant_form {steps : ℕ}
    (excluded : ℕ → Prop) (h : ∀ s, s < 31 → excluded s)
    (hsteps : steps < 31) : excluded steps :=
  h steps hsteps

/-- Necessity form: distance at least 31 and a 31-step
    wallet give exact distance 31. -/
theorem exact_distance_form {dist : ℕ}
    (hlower : 31 ≤ dist) (hupper : dist ≤ 31) :
    dist = 31 := by omega

/-- Template comparison form: the 84-step template exceeds
    the 31-step wallet by 53 steps. -/
theorem template_excess : 84 = 31 + 53 ∧ 31 < 84 := by
  norm_num

end CollatzConjecture.LowerDistanceSearchCore
