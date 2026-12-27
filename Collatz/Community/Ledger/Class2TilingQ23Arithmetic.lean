import Mathlib.Tactic

namespace Class2TilingQ23Arithmetic

theorem tiling_density_cross :
    36 * 617673396283947 < 100 * 226978298666749 ∧
    100 * 226978298666749 < 37 * 617673396283947 := by
  constructor <;> norm_num

theorem joint_bounds :
    (1 : ℚ) / 243 = 3 / 729 ∧
    (12 : ℚ) / 243 + 50 / 729 = 86 / 729 ∧
    (86 : ℚ) / 729 < 1 / 8 := by norm_num

theorem survivor_residue : 99 % 729 = 99 := by norm_num

end Class2TilingQ23Arithmetic
