import Mathlib.Tactic

namespace PhaseSixSelectorArithmetic

theorem partition_count : 6 + 10 = 16 := by norm_num

theorem retained_ceilings :
    157024168 ≤ 157540016 ∧ 157540016 < 178282968 ∧
    178282968 < 186408589 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem mean_denominator : 720896 = 2 ^ 16 * 11 := by norm_num

/-- Retained fraction ceiling in rational form. -/
theorem retained_fraction_lt :
    (157540016 : ℚ) / 720896 < 219 := by norm_num

#print axioms retained_ceilings

end PhaseSixSelectorArithmetic
