import Mathlib
import Collatz.Community.Ledger.JoinedCylinderThetaCeilingAssembly

/-! JoinedCylinderThetaCeilingSharp (lean-g, 2026-12-18).
Sharpness of the assembled ceiling for lean-0105644e2c0d: at
k = 2, theta = 1 / 2^f and C at the phase floor, theta * C is
exactly 32/9, so neither strict hypothesis in the assembly can
be dropped in general. Explicit values only; embedding at actual
cylinders NOT established. -/

namespace CollatzConjecture.JoinedCylinderThetaCeilingSharp

theorem theta_mul_C_eq_at_k2 (f : ℕ) :
    (1 / (2 : ℚ) ^ f)
        * (((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (2 - 1) - 1))
          / (3 : ℚ) ^ 2)
      = (32 : ℚ) / 9 := by
  have h2f : (0 : ℚ) < (2 : ℚ) ^ f := by positivity
  rw [mul_div_assoc, ← mul_assoc,
    one_div_mul_cancel (ne_of_gt h2f), one_mul]
  norm_num

theorem not_gt_at_k2 (f : ℕ) :
    ¬ (32 : ℚ) / 9
      < (1 / (2 : ℚ) ^ f)
        * (((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (2 - 1) - 1))
          / (3 : ℚ) ^ 2) := by
  rw [theta_mul_C_eq_at_k2 f]
  exact lt_irrefl _

end CollatzConjecture.JoinedCylinderThetaCeilingSharp
