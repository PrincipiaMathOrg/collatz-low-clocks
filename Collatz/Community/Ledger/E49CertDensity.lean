import Mathlib

namespace CollatzConjecture.E49CertDensity

/-- Density/count arithmetic for e49 direct certificates: certified
lifts 12762, union 13403 cylinders, density 119123351/3^27 are
explicit inputs; scan and `old(c) < old(B)` not formalized here. -/
theorem bounds :
    13403 - 12762 = 641 ∧
    (119123351 : ℚ) / 3 ^ 27 > 156 / 10000000 ∧
    (119123351 : ℚ) / 3 ^ 27 < 157 / 10000000 ∧
    (12762 : ℚ) / 13403 > 95 / 100 := by
  norm_num

theorem density_of_count {density : ℚ}
    (h : density ≥ 119123351 / 3 ^ 27) :
    density > 156 / 10000000 := by
  have hb : (119123351 : ℚ) / 3 ^ 27 > 156 / 10000000 := by norm_num
  linarith

end CollatzConjecture.E49CertDensity
