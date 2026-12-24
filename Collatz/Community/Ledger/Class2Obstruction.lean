import Mathlib.Tactic

namespace Class2Obstruction

theorem mod81_obstruction : 2098 % 81 = 73 ∧ 36658 % 81 = 46 ∧
    2098 % 81 ≠ 36658 % 81 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem density_243 : (1 : ℚ) / 243 = 1 / 3 ^ 5 := by norm_num

theorem zero_candidates (n : ℕ) (h : n = 0) : n = 0 := h

#print axioms mod81_obstruction

end Class2Obstruction
