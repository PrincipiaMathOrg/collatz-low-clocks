import Mathlib.Tactic

/-!
Min-over-scales dyadic profile barrier, finite conditional form
(part `lean-87922226db9f`).  The dyadic profile values and the large
`t_s` input enter as explicit hypotheses; the `S_s` bound itself is
not proved here.
-/

namespace MinDyadicProfileBarrier

variable {ι : Type*} [DecidableEq ι] {scales : Finset ι}
  {profile : ι → ℝ} {theta : ℝ}

/-- The minimum profile over a nonempty finite set of scales is
attained at some scale. -/
theorem exists_scale_eq_min (hne : scales.Nonempty) :
    ∃ j ∈ scales, profile j = scales.inf' hne profile := by
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hne profile
  exact ⟨j, hj, hjeq.symm⟩

/-- The scale minimum is at most every scale profile. -/
theorem min_le_profile (hne : scales.Nonempty) {j : ι} (hj : j ∈ scales) :
    scales.inf' hne profile ≤ profile j :=
  Finset.inf'_le profile hj

/-- Barrier form: if every scale profile is at least `theta`, then the
min-over-scales profile is at least `theta`; it cannot certify a bound
below `theta`. -/
theorem theta_le_min_of_forall (hne : scales.Nonempty)
    (h : ∀ j ∈ scales, theta ≤ profile j) :
    theta ≤ scales.inf' hne profile :=
  Finset.le_inf' hne profile h

/-- Contrapositive barrier: if the min-over-scales profile is below
`theta`, some scale profile is below `theta`. -/
theorem exists_profile_lt_of_min_lt (hne : scales.Nonempty)
    (h : scales.inf' hne profile < theta) :
    ∃ j ∈ scales, profile j < theta := by
  obtain ⟨j, hj, hjeq⟩ := exists_scale_eq_min (scales := scales)
    (profile := profile) hne
  exact ⟨j, hj, hjeq.symm ▸ h⟩

/-- Large-`t_s` form: if at every scale the profile dominates the
barrier contribution `c * t` (explicit hypothesis packaging the large
`t_s` input), then the min-over-scales profile dominates `c * t`, so
minimising over scales cannot remove that barrier term. -/
theorem barrier_term_le_min (hne : scales.Nonempty) {c t : ℝ}
    (h : ∀ j ∈ scales, c * t ≤ profile j) :
    c * t ≤ scales.inf' hne profile :=
  theta_le_min_of_forall hne h

/-- Two-sided sandwich: the scale minimum lies between any uniform
lower barrier and every individual scale profile. -/
theorem min_mem_Icc (hne : scales.Nonempty)
    (h : ∀ j ∈ scales, theta ≤ profile j) {j : ι} (hj : j ∈ scales) :
    scales.inf' hne profile ∈ Set.Icc theta (profile j) :=
  ⟨theta_le_min_of_forall hne h, min_le_profile hne hj⟩

end MinDyadicProfileBarrier
