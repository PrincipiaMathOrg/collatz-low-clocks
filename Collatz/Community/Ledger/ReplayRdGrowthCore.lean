import Mathlib.Tactic

-- Independent R_d replay, second staged slice (lean-a6885f87a03b).
-- Distinct exact growth arithmetic for the stated m70 frontier
-- values and abstract doubling-deficit / ratio-band forms.
-- NOT established: independent replay of R_d/L_d from the
-- hash-pinned pools, m70/r16s4 frontier validation,
-- certificate/hash of open frontier lists, isolation.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.ReplayRdGrowthCore

theorem frontier_growth_exact :
    28759 - 14515 = 14244 ∧ 57006 - 28759 = 28247 ∧
    113055 - 57006 = 56049 ∧
    2 * 14515 - 28759 = 271 ∧ 2 * 28759 - 57006 = 512 ∧
    2 * 57006 - 113055 = 957 := by
  norm_num

theorem frontier_ratio_band :
    19 * 14515 < 10 * 28759 ∧ 28759 < 2 * 14515 ∧
    19 * 28759 < 10 * 57006 ∧ 57006 < 2 * 28759 ∧
    19 * 57006 < 10 * 113055 ∧ 113055 < 2 * 57006 := by
  norm_num

/-- Doubling-deficit form: if the next frontier count falls
    short of doubling by `d`, the shortfall is exactly the
    doubling deficit. -/
theorem doubling_deficit {r s d : ℕ} (h : s + d = 2 * r) :
    2 * r - s = d := by omega

/-- Ratio-band form: a count strictly between 1.9x and 2x
    the previous count has positive doubling deficit smaller
    than one tenth of the previous count. -/
theorem ratio_band_deficit {r s : ℕ}
    (hlo : 19 * r < 10 * s) (hhi : s < 2 * r) :
    0 < 2 * r - s ∧ 10 * (2 * r - s) < r := by omega

/-- Pool-size comparison form from the stated row counts. -/
theorem pool_rows_exact :
    29464 - 6698 = 22766 ∧ 55773 - 12956 = 42817 ∧
    27988 - 6623 = 21365 ∧ 4 * 6698 < 29464 := by
  norm_num

end CollatzConjecture.ReplayRdGrowthCore
