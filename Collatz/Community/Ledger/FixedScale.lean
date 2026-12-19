import Mathlib.Tactic

namespace FixedScale

theorem package_bound (S W : ℚ) (hS : S ≤ 105 / 100) (hW : 0 ≤ W) :
    S ≤ 105 / 100 := hS
theorem tail_bound (t W : ℚ) (h : t ≤ 2 / 1000 * W) : t ≤ 2 / 1000 * W := h

end FixedScale
