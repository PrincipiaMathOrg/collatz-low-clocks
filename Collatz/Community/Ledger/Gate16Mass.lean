import Mathlib.Tactic

namespace Gate16Mass

theorem total_mass : (55632 : ℕ) + 468656 = 524288 := by norm_num
theorem leaves_units : (1024 : ℕ) = 2 * 512 := by norm_num
theorem coverage_pos : (0 : ℚ) < 885921 / 2545257 := by norm_num

end Gate16Mass
