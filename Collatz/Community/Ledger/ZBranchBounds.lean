import Mathlib.Tactic

/-
Z branch bounds core: min branch Z/2+1/2, max (3Z+1)/2,
rho gamma=1/2 arithmetic, even-stretch count bound form.
-/

namespace ZBranchBounds

theorem min_le_max (Z : ℚ) (hZ : 0 ≤ Z) :
    Z / 2 + 1 / 2 ≤ (3 * Z + 1) / 2 := by linarith

theorem branch_bounds (Z Z0 Z1 : ℚ) (hZ : 0 ≤ Z)
    (h0 : Z0 ≤ Z / 2 + 1 / 2) (h1 : Z1 ≤ (3 * Z + 1) / 2) :
    min Z0 Z1 ≤ Z / 2 + 1 / 2 ∧ max Z0 Z1 ≤ (3 * Z + 1) / 2 := by
  constructor
  · exact le_trans (min_le_left _ _) h0
  · exact max_le (le_trans h0 (min_le_max Z hZ)) h1

theorem even_stretch_bound (v L : ℕ) (h : v ≤ L) :
    2 ^ (v - 1) ≤ 2 ^ L := by
  apply Nat.pow_le_pow_right (by norm_num)
  omega

theorem c_abs (e : ℕ) : 3 ^ e - 1 < 3 ^ e := by
  have h : 0 < 3 ^ e := by positivity
  omega

end ZBranchBounds
