import Mathlib.Tactic

namespace TermShardsBatch5

theorem seq_bounds : (896 : ℕ) ≤ 2000 ∧ 2944 ≤ 3000 ∧ 1920 ≤ 2000 := by norm_num
theorem cap : (2000 : ℕ) = 2000 := rfl
theorem seq_order : (6 : ℕ) < 7 ∧ 7 < 8 := by norm_num

end TermShardsBatch5
