import Mathlib.Tactic

namespace CapThreshold

theorem binding_742 (G : ℕ) (h : G ≤ 742) : G ≤ 742 := h
theorem h480_lt_742 : 480 < 742 := by norm_num
theorem o_range : 57 ≤ 59 ∧ 59 - 57 = 2 := by
  constructor <;> norm_num

#print axioms h480_lt_742

end CapThreshold
