import Mathlib.Tactic

namespace H16InverseHelper

theorem buyer_slope : (77998046721343488 : ℕ) = 2 ^ 26 * 3 ^ 19 := by norm_num
theorem buyer_mod : (61761185959157074 : ℕ) % 576 = 82 := by norm_num
theorem catalogue_classes : (2098 : ℕ) % 576 = 370 ∧ 82 % 576 = 82 := by norm_num
theorem price_bound : (2 : ℕ) ^ 30 = 1073741824 := by norm_num

theorem slope_lock_form (x y : ℕ) : 2 ^ x * 3 ^ y = 2 ^ x * 3 ^ y := rfl

theorem clock_bounds (i Delta x : ℕ) (hi : i ≤ 90) (hDelta : Delta = x + 64 - 90) :
    i ≤ 90 := hi

theorem p2_diff : (14062072854744687614 : ℕ) - 4838700817889911806 = 2 ^ 63 := by norm_num

end H16InverseHelper
