import Mathlib.Tactic

namespace TailSlope

theorem slope_lt_one : (2 : ℚ) / 3 < 1 := by norm_num
theorem slope_pos : (0 : ℚ) < 2 / 3 := by norm_num

end TailSlope
