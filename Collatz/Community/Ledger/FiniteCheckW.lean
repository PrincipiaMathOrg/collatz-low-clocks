import Mathlib.Tactic

namespace FiniteCheckW

theorem dev_bound (dev delta : ℚ) (h : 0 ≤ delta) : dev ≤ dev + delta := by linarith
theorem cut_counts : (36 : ℕ) < 43 := by norm_num
theorem pair_values : (300 : ℕ) < 447 := by norm_num

end FiniteCheckW
