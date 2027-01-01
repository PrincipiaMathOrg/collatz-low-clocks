import Mathlib.Tactic

namespace BridgeT16

theorem slope : (2187 : ℚ) / 65536 < 1 := by norm_num
theorem slope_pos : (0 : ℚ) < 2187 / 65536 := by norm_num
theorem t16 : (16 : ℕ) = 16 := rfl

end BridgeT16
