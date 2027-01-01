import Mathlib.Tactic

namespace Gate16T591

theorem slope : 2 ^ 34 * 3 ^ 8 = 112717121716224 := by norm_num
theorem mass_pos : (0 : ℚ) < 524288 / 2545257 := by norm_num
theorem d_form (u : ℕ) :
    65219903909650 + 112717121716224 * u ≥ 65219903909650 := by omega

end Gate16T591
