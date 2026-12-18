import Mathlib.Tactic

namespace EndpointRatio398409

theorem two_O0 {O0 c0 : ℤ} (h : 2 * O0 = 9 * c0 + 2) :
    2 * O0 - 9 * c0 = 2 := by linarith

/-- Cross-multiplied exact bounds `569/100 < 14323131/2514898 < 57/10`. -/
theorem ratio1_cross :
    569 * 2514898 < 100 * 14323131 ∧
    10 * 14323131 < 57 * 2514898 := by
  constructor <;> norm_num

/-- Cross-multiplied exact bounds `569/100 < 167378139/29388754 < 57/10`. -/
theorem ratio2_cross :
    569 * 29388754 < 100 * 167378139 ∧
    10 * 167378139 < 57 * 29388754 := by
  constructor <;> norm_num

end EndpointRatio398409
