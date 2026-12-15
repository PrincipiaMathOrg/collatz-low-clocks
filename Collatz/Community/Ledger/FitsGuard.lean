import Mathlib.Tactic

namespace FitsGuard

theorem centre : (-17 : ℚ) / 243 < 0 := by norm_num
theorem clock_bound (N : ℕ) : 4 * N + 100 > N := by omega

end FitsGuard
