import Mathlib.Tactic

namespace RScaleDescentArithmetic

theorem scale_descent {b O : ℚ} (hb : 82 ≤ b) (hO : 2 * O ≤ 9 * b + 2) :
    (243 * O + 10) / 128 < 9 * b - 1 := by linarith

theorem shield_descendant_lt {b O d : ℚ} (hb : 82 ≤ b)
    (hO : 2 * O ≤ 9 * b + 2) (hd : d ≤ (243 * O + 10) / 128) :
    d < 9 * b - 1 := lt_of_le_of_lt hd (scale_descent hb hO)

end RScaleDescentArithmetic
