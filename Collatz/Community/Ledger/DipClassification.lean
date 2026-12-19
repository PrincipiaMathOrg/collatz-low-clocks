import Mathlib.Tactic

namespace DipClassification

theorem ten_lengths : ([1,2,3,4,5,6,7,8,9,10] : List ℕ).length = 10 := by norm_num
theorem rho_gt_one (rho : ℚ) (h : 1 < rho) : 0 < rho := by linarith

end DipClassification
