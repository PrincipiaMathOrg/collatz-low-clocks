import Mathlib.Tactic

namespace GCaps

theorem caps : 692 ≤ 695 ∧ 695 ≤ 698 ∧ 698 < 742 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem cap_gap : 742 - 698 = 44 := by norm_num
theorem h480 : 480 = 32 * 15 := by norm_num

#print axioms caps

end GCaps
