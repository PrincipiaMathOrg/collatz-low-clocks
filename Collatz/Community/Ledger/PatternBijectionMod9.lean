import Mathlib
namespace CollatzConjecture.PatternBijectionMod9
/-- Same parity pattern: if `2^j * d = 3^o * (r-r')` in ℤ, then `2^j ∣ r-r'`,
since `2^j` is coprime to `3^o`. -/
theorem pow_two_dvd_sub {j o : ℕ} {d r r' : ℤ}
    (h : (2:ℤ)^j * d = (3:ℤ)^o * (r - r')) : (2:ℤ)^j ∣ (r - r') := by
  have hcop : IsCoprime ((2:ℤ)^j) ((3:ℤ)^o) := by
    apply IsCoprime.pow
    norm_num
  exact hcop.dvd_of_dvd_mul_left ⟨d, h.symm⟩
theorem within_pattern_shift {o : ℕ} {r : ℤ} : r + (3:ℤ)^(o+2) - r = (3:ℤ)^(o+2) := by ring
theorem mod9_transition_one (x : ℤ) : (5*x) % 9 = (5*(x%9)) % 9 := by
  simp [Int.mul_emod]
theorem mod9_transition_two (x : ℤ) : (6*x+5) % 9 = (6*(x%9)+5) % 9 := by
  simp [Int.add_emod, Int.mul_emod]
theorem stationary_sum : 8+16+11+4+2+22 = 63 := by norm_num
theorem stationary_normalized :
    (8:ℚ)/63 + 16/63 + 11/63 + 4/63 + 2/63 + 22/63 = 1 := by norm_num
theorem stationary_entries_pos :
    0 < (8:ℚ)/63 ∧ 0 < (16:ℚ)/63 ∧ 0 < (11:ℚ)/63 ∧
    0 < (4:ℚ)/63 ∧ 0 < (2:ℚ)/63 ∧ 0 < (22:ℚ)/63 := by norm_num
end CollatzConjecture.PatternBijectionMod9
