import Mathlib.Tactic

namespace Class2H2Zero

theorem obstruction : (2098 : ℕ) % 81 = 73 ∧ (36658 : ℕ) % 81 = 46 := by
  norm_num
theorem density : (1 : ℚ) / 243 > 0 := by norm_num
theorem v_form (w : ℕ) : 2 + 3 * w ≥ 2 := by omega

end Class2H2Zero
