import Mathlib

namespace CollatzConjecture.ProjectionKappa

/-- Conditional core for the projection kappa identity.
Kappa, the projection and StepOnS are not defined in the part/thread,
so they are explicit inputs. Proved exactly: projection algebra --
if kappa x = a x / b with b != 0 then b * kappa x = a x; scaling and
additivity of a linear projection form; and kappa = 1 iff a = b
(when b != 0). -/
theorem kappa_mul {a b : ℚ} (hb : b ≠ 0) : b * (a / b) = a := by
  field_simp

theorem kappa_eq_one {a b : ℚ} (hb : b ≠ 0) : a / b = 1 ↔ a = b := by
  field_simp

theorem kappa_add {a₁ a₂ b : ℚ} : (a₁ + a₂) / b = a₁ / b + a₂ / b := by
  ring

theorem kappa_scale {t a b : ℚ} : (t * a) / b = t * (a / b) := by
  ring

theorem kappa_le_of_le {a b c : ℚ} (hb : 0 < b) (h : a ≤ c) :
    a / b ≤ c / b :=
  div_le_div_of_nonneg_right h hb.le

end CollatzConjecture.ProjectionKappa
