import Mathlib.Tactic

namespace ShieldPriceKill2526Arithmetic

theorem fee_ratio : (2 : ℚ) ^ 65 / 2 ^ 30 = 2 ^ 35 := by norm_num
theorem fee_ratio_gt : (414000 : ℚ) < 2 ^ 65 / 2 ^ 30 := by norm_num

theorem not_stock_le {stockO stockC : ℚ} (hC : 0 < stockC)
    (h : 414000 < stockO / stockC) : ¬ stockO ≤ stockC := by
  intro hle
  have : stockO / stockC ≤ 1 := by
    rw [div_le_one hC]; exact hle
  linarith

theorem c_formula_pos {O : ℚ} (hO : 0 ≤ O) : 0 < 82944 * O + 75538 := by
  positivity

end ShieldPriceKill2526Arithmetic
