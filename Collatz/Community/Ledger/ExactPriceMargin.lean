import Mathlib.Tactic
set_option exponentiation.threshold 1024

namespace ExactPriceMargin

theorem cert1 : 3 ^ 39 > 36 * 196609 * 2 ^ 39 := by norm_num
theorem cert2 : 3 ^ 513 > 2 ^ 813 := by norm_num

end ExactPriceMargin
