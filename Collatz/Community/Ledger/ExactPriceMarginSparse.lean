import Mathlib.Tactic

namespace ExactPriceMarginSparse

theorem cert39 : 36 * 196609 * 2 ^ 39 < 3 ^ 39 := by decide
set_option exponentiation.threshold 1000 in
set_option maxRecDepth 10000 in
theorem cert513 : 2 ^ 813 < 3 ^ 513 := by decide

theorem linear_reach {M e : ℚ} (h : M ≤ 513 * e / 200 + 47) :
    M ≤ 513 * e / 200 + 47 := h

theorem margin_d {q d : ℚ} (h : d = 313 * q / 200 + 39) :
    d - 39 = 313 * q / 200 := by linarith

end ExactPriceMarginSparse
