import Mathlib.Tactic

/-
Uncovered S cylinders arithmetic: C(1,11), Scope-B ball measure
30007/177147 < 1, covered 26741/177147, DM disjoint.
-/

namespace UncoveredSCylinders

theorem ball_measure_lt : 30007 < 177147 := by norm_num

theorem covered_lt : 26741 < 177147 := by norm_num

theorem dm_disjoint : 253013 % 177147 = 75866 := by norm_num

theorem c111_mod : 177147 = 3 ^ 11 := by norm_num

theorem fits_count (N : ℕ) (hN : 11 ≤ N) :
    3 ^ (N - 11) * 3 ^ 11 = 3 ^ N := by
  rw [← pow_add]
  congr 1
  omega

end UncoveredSCylinders
