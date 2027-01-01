import Mathlib.Tactic

namespace Gate16T591Arithmetic

theorem slope : 2 ^ 34 * 3 ^ 8 = 112717121716224 := by norm_num

theorem affine_D (u : ℤ) :
    65219903909650 + 112717121716224 * u =
    65219903909650 + (2 ^ 34 * 3 ^ 8) * u := by norm_num

theorem mass_fraction : (524288 : ℚ) / 2545257 < 1 := by norm_num

end Gate16T591Arithmetic
