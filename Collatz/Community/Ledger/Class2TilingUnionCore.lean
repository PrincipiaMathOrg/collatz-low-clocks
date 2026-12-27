import Mathlib
/-!
# Class2 tiling Middle union: exact rational core
Exact-verified: Middle 121547812495/7625597484987 =
Joint 121447350463/7625597484987 + Direct 5104/387420489,
denominators 3^27 and 3^18. NOT established: clause-class
list, union identification, Called/Foot, either open step.
-/
namespace CollatzConjecture.Class2TilingUnionCore
theorem denom : (387420489 : ℕ) = 3 ^ 18 ∧
    (7625597484987 : ℕ) = 3 ^ 27 := by norm_num
theorem middle_eq_joint_add_direct :
    (121547812495 : ℚ) / 7625597484987 =
      121447350463 / 7625597484987 + 5104 / 387420489 := by norm_num
theorem middle_lt_two_percent :
    (121547812495 : ℚ) / 7625597484987 < 2 / 100 := by norm_num
theorem conditional {x : ℚ}
    (h : x = 121447350463 / 7625597484987 + 5104 / 387420489) :
    x = 121547812495 / 7625597484987 := by
  rw [h]; exact middle_eq_joint_add_direct.symm
end CollatzConjecture.Class2TilingUnionCore
