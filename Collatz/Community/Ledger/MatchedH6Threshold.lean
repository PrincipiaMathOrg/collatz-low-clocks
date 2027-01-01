import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MatchedH6Threshold

/-- Threshold interface: guard share at most `161/300` is below the
`2/3` closure threshold, so census contact alone (lower bound
`1.907`, an unproved input) cannot close; full `S` price is needed. -/
theorem certificate {share census : ℚ}
    (hshare : share ≤ 161 / 300) (hcensus : 1907 / 1000 ≤ census) :
    share < 2 / 3 ∧ 1907 / 1000 ≤ census := by
  refine ⟨?_, hcensus⟩
  have : (161 : ℚ) / 300 < 2 / 3 := by norm_num
  linarith

theorem gap : (2 : ℚ) / 3 - 161 / 300 = 39 / 300 := by norm_num

theorem sanity : (161 : ℚ) / 300 < 2 / 3 := by norm_num

end MatchedH6Threshold
