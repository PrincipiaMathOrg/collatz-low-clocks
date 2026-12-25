import Mathlib.Tactic

namespace DigitBlockPaid

theorem depth_bound : (80 : ℕ) > 11 := by norm_num
theorem fraction_pos : (0 : ℚ) < 1 / 3 ^ 69 := by positivity

end DigitBlockPaid
