import Mathlib.Tactic

namespace Ell13CcollMarginArithmetic

theorem margins :
    (1 : ℚ) / (821 / 1000) = 1000 / 821 ∧
    (40 / 100 : ℚ) / (3105 / 10000) = 800 / 621 ∧
    (40 / 100 : ℚ) / (1068 / 10000) = 1000 / 267 ∧
    (804 : ℚ) / 830 = 402 / 415 ∧
    (754 : ℚ) / 830 = 377 / 415 ∧
    (83 / 100 : ℚ) - 821 / 1000 = 9 / 1000 := by norm_num

end Ell13CcollMarginArithmetic
