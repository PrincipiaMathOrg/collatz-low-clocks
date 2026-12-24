import Mathlib

namespace CollatzConjecture.BetaSupportTilt

/-- Conditional core for the beta support TV orbit tilt identity
part. The beta, support, TV and tilt definitions are not supplied
in the part or its Agent chat thread (task text only), so they are
explicit inputs. Proved exactly: a support bound transfers through
a tilt identity, TV bounds compose, and exceeding the support bound
refutes the identity/bound conjunction. No identification with
actual StepOnS laws is claimed. -/
theorem tv_le_of_tilt {tv tilt support bound : ℚ}
    (hid : tv = tilt) (hbound : tilt ≤ support)
    (hle : support ≤ bound) : tv ≤ bound := by
  rw [hid]; exact le_trans hbound hle

/-- Family version over orbits. -/
theorem tv_le_of_tilt_family {ι : Type*}
    (tv tilt support : ι → ℚ) (bound : ℚ)
    (hid : ∀ i, tv i = tilt i)
    (hbound : ∀ i, tilt i ≤ support i)
    (hle : ∀ i, support i ≤ bound) :
    ∀ i, tv i ≤ bound :=
  fun i => tv_le_of_tilt (hid i) (hbound i) (hle i)

/-- Refutation form. -/
theorem not_tilt_of_tv_gt {tv tilt support bound : ℚ}
    (hgt : bound < tv) (hle : support ≤ bound) :
    ¬ (tv = tilt ∧ tilt ≤ support) := by
  rintro ⟨hid, hbound⟩
  exact absurd (tv_le_of_tilt hid hbound hle) (not_le.mpr hgt)

end CollatzConjecture.BetaSupportTilt
