import Mathlib

namespace CollatzConjecture.ExtremalCylinderSurvival

/-- Conditional core for the extremal cylinder survival / nu3 cap part.
The definitions of the cylinder, survival quantity and `nu3` are not
supplied in the part or its Agent chat thread (task text only), so
they are explicit inputs. Proved exactly: a survival bound transfers
through the cap `nu3 V = nu3 A`, survival is monotone in the cap, and
exceeding the cap refutes the bound. No identification with actual
Row314 cylinders is claimed. -/
theorem survival_le_of_cap {surv nuV nuA cap : ℚ}
    (hcap : nuV = nuA) (hbound : surv ≤ nuV) (hle : nuA ≤ cap) :
    surv ≤ cap := by
  rw [hcap] at hbound
  exact le_trans hbound hle

/-- Family version over cylinders. -/
theorem survival_le_of_cap_family {ι : Type*}
    (surv nuV nuA : ι → ℚ) (cap : ℚ)
    (hcap : ∀ i, nuV i = nuA i)
    (hbound : ∀ i, surv i ≤ nuV i)
    (hle : ∀ i, nuA i ≤ cap) :
    ∀ i, surv i ≤ cap :=
  fun i => survival_le_of_cap (hcap i) (hbound i) (hle i)

/-- Contrapositive: survival above the cap refutes the conjunction
of the nu3 cap identity and the survival bound. -/
theorem not_cap_of_survival_gt {surv nuV nuA cap : ℚ}
    (hgt : cap < surv) (hle : nuA ≤ cap) :
    ¬ (nuV = nuA ∧ surv ≤ nuV) := by
  rintro ⟨hcap, hbound⟩
  rw [hcap] at hbound
  exact absurd (le_trans hbound hle) (not_le.mpr hgt)

end CollatzConjecture.ExtremalCylinderSurvival
