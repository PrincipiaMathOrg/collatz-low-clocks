import Mathlib.Tactic

namespace SmallLabelChildrenAccounting

theorem covered_outstanding :
    (111 : ℚ) / 243 + 132 / 243 = 1 ∧
    243 - 111 = 132 ∧
    (132 : ℚ) / 243 = 44 / 81 := by norm_num

theorem binary_subfamily_percent :
    (520265 : ℚ) / 1000000 = 104053 / 200000 := by norm_num

theorem wallet_trace_ratios :
    (-40 : ℚ) / 1000 = -1 / 25 ∧
    (-470 : ℚ) / 1000 = -47 / 100 ∧
    (-572 : ℚ) / 1000 = -143 / 250 ∧
    (-239 : ℚ) / 1000 = -239 / 1000 := by norm_num

end SmallLabelChildrenAccounting
