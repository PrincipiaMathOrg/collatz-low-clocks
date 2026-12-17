import Mathlib.Tactic

namespace BetaOrderingSeeds

theorem chart_N (m : ℕ) (hm : m < 152) : 10 + 11 * m < 10 + 11 * 152 := by omega
theorem seed_bound : 10 + 11 * 151 = 1671 := by norm_num
theorem beta_order_trans {a b c : ℚ} (h1 : a < b) (h2 : b < c) : a < c := lt_trans h1 h2

end BetaOrderingSeeds
