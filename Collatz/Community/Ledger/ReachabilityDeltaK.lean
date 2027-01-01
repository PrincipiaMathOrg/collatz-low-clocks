import Mathlib.Tactic

/-
(0,M) reachability descent arithmetic (rational form):
base cases, halving, odd descent bounds, delta positivity.
-/

namespace ReachabilityDeltaK

theorem base_one : (3 * (1 : ℚ) + 1) / 2 = 2 := by norm_num
theorem base_neg_one : (3 * (-1 : ℚ) - 1) / 2 = -2 := by norm_num

theorem even_halve_pos (M : ℚ) (hM : 0 < M) : M / 2 < M := by linarith
theorem even_halve_neg (M : ℚ) (hM : M < 0) : M < M / 2 := by linarith

theorem odd_pos_descent (M m : ℚ) (hM : 1 < M) (hm : 1 < m)
    (hle : m ≤ (3 * M + 1) / 2) : (m - 1) / 2 < M := by linarith

theorem odd_neg_descent (M m : ℚ) (hM : M < -1) (hm : m < -1)
    (hle : (3 * M - 1) / 2 ≤ m) : M < (m + 1) / 2 ∧ (m + 1) / 2 < 0 := by
  constructor <;> linarith

theorem delta_pos (L : ℕ) : (0 : ℚ) < 1 / 2 ^ L := by positivity

end ReachabilityDeltaK
