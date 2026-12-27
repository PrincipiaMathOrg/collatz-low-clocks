import Mathlib.Tactic

namespace PhaseSixSelector

theorem partition_counts : (6 : ℕ) + 10 = 16 := by norm_num
theorem retained_ceilings :
    (157024168 : ℕ) ≤ 157540016 ∧ 157540016 < 178282968 ∧
    178282968 < 186408589 := by norm_num
theorem denominator : (720896 : ℕ) = 720896 := rfl
theorem projection_range : (16 : ℕ) ≤ 128 := by norm_num

end PhaseSixSelector
