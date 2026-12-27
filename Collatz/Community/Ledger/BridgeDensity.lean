import Mathlib.Tactic

namespace BridgeDensity

theorem slope_factor : (78 : ℚ) / 81 = 26 / 27 := by norm_num
theorem slope_lt_one : (78 : ℚ) / 81 < 1 := by norm_num

/-- Density 3^(6-O) for O ≥ 11 is at most 3^(-5) = 1/243 in
    integer form: 3^(O-6) ≥ 243. -/
theorem period_ge (O : ℕ) (hO : 11 ≤ O) : 243 ≤ 3 ^ (O - 6) := by
  have h : 5 ≤ O - 6 := by omega
  calc 243 = 3 ^ 5 := by norm_num
    _ ≤ 3 ^ (O - 6) := Nat.pow_le_pow_right (by norm_num) h

theorem a_mod16 : 9 % 16 = 9 := by norm_num

#print axioms period_ge

end BridgeDensity
