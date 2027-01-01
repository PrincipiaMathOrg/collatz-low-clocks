import Mathlib.Tactic

namespace B15R28MeasureArithmetic

theorem measure_sum : (17 : ℚ) / 27 + 30 / 243 = 61 / 81 := by norm_num
theorem remaining_budget : (1 : ℚ) - 61 / 81 = 20 / 81 := by norm_num
theorem survivor_count : 105 - 15 = 90 := by norm_num
theorem survivor_fraction : (90 : ℚ) / 243 = 10 / 27 := by norm_num

theorem exponent_mem {r h odd m i : ℤ}
    (h1 : (12 - r) + 2 * h + odd - (m - i) = 13 ∨
          (12 - r) + 2 * h + odd - (m - i) = 14) :
    (12 - r) + 2 * h + odd - (m - i) ∈ ({13, 14} : Finset ℤ) := by
  rcases h1 with h1 | h1 <;> simp [h1]

end B15R28MeasureArithmetic
