import Mathlib.Tactic

namespace MarkForcedUnmarked

theorem residues : (220 : ℕ) % 256 = 220 ∧ 106 % 256 = 106 ∧
    916 % 4096 = 916 ∧ 1634 % 4096 = 1634 := by norm_num
theorem grade_indices : (413 : ℕ) % 729 = 413 ∧ 244 % 729 = 244 := by norm_num
theorem chart3 : (2 : ℕ) ^ 18 = 262144 := by norm_num
theorem distinct_classes : (220 : ℕ) ≠ 106 ∧ 916 ≠ 1634 ∧ 413 ≠ 244 := by norm_num

end MarkForcedUnmarked
