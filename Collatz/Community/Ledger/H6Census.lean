import Mathlib.Tactic

namespace H6Census

theorem densities :
    (491 : ℚ) / 65536 < 7176 / 65536 ∧
    (59 : ℚ) / 16384 < 1320 / 16384 ∧
    (7176 : ℚ) / 65536 < 1 / 9 ∧
    (1320 : ℚ) / 16384 < 1 / 12 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem denom16 : 65536 = 2 ^ 16 := by norm_num
theorem denom14 : 16384 = 2 ^ 14 := by norm_num

#print axioms densities

end H6Census
