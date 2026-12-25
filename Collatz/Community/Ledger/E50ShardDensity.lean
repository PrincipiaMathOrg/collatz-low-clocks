import Mathlib

namespace CollatzConjecture.E50ShardDensity

/-- Density arithmetic for the e50 shard certificates: the certified
count/density input is an explicit hypothesis; the shard scan and
`old(c) < old(B)` certificates are not formalized here. -/
theorem density_bounds :
    (120040190 : ℚ) / 3 ^ 27 > 157 / 10000000 ∧
    (120040190 : ℚ) / 3 ^ 27 < 158 / 10000000 ∧
    (119630816 : ℚ) / 3 ^ 27 < 120040190 / 3 ^ 27 := by
  norm_num

theorem density_of_count {density : ℚ}
    (h : density ≥ 120040190 / 3 ^ 27) :
    density > 157 / 10000000 := by
  have hb : (120040190 : ℚ) / 3 ^ 27 > 157 / 10000000 := by norm_num
  linarith

end CollatzConjecture.E50ShardDensity
