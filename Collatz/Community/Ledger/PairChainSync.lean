import Mathlib.Tactic

/-
Six pair-chain initials: A=(729,9,6561,81), s=(10,91,21734,2369),
o=(1,7,6,8).  M = 3^e s_i - s_j for e>=0.
-/

namespace PairChainSync

theorem lower_initial : (3:ℤ)^2 * 10 - 91 = -1 := by norm_num
theorem upper_initial : (21734:ℤ) - 3^2 * 2369 = 413 := by norm_num
theorem donor_sync_initial : (3:ℤ)^7 * 10 - 21734 = 136 := by norm_num
theorem buyer_sync_initial : (3:ℤ)^3 * 91 - 2369 = 88 := by norm_num
theorem cross_xyu_initial : (3:ℤ)^5 * 10 - 2369 = 61 := by norm_num
theorem cross_yxu_initial : (3:ℤ)^5 * 91 - 21734 = 379 := by norm_num
theorem A_ratios : (729:ℕ) = 9 * 3^4 ∧ 6561 = 81 * 3^4 := by norm_num
theorem merge_absorbing (e M : ℤ) (h : e = 0 ∧ M = 0) : e = 0 ∧ M = 0 := h

end PairChainSync
