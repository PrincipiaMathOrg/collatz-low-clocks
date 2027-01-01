import Mathlib

namespace CollatzConjecture.EarlyStoppingObstruction

/-- The exact threshold from the part: `Q = 5308443 / 4 > 0`. -/
theorem Q_pos : (0 : ℚ) < 5308443 / 4 := by norm_num

/-- For every fixed subthreshold factor `0 ≤ c < 1`, the gain
interval `(c * Q, Q)` is nonempty: the midpoint factor
`(c + 1) / 2` lands strictly inside. Early stopping at any fixed
gain factor `c < 1` therefore cannot exhaust the interval. -/
theorem gain_interval_nonempty {c : ℚ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    c * (5308443 / 4) < (c + 1) / 2 * (5308443 / 4)
      ∧ (c + 1) / 2 * (5308443 / 4) < 5308443 / 4 := by
  constructor <;> nlinarith [Q_pos]

/-- Conditional-mass obstruction core: if the conditional mass of
all continuations reaching the threshold is below `83 / 96`, then
the complementary proportion outside those payments exceeds
`13 / 96`. Exact arithmetic: `1 - 83/96 = 13/96`. -/
theorem outside_proportion_gt {p : ℚ} (hp : p < 83 / 96) :
    13 / 96 < 1 - p := by linarith

/-- Non-strict form: mass at most `83 / 96` leaves at least
`13 / 96` outside. -/
theorem outside_proportion_ge {p : ℚ} (hp : p ≤ 83 / 96) :
    13 / 96 ≤ 1 - p := by linarith

/-- Combined core: a subthreshold gain interval is nonempty while
a positive proportion `> 13 / 96` remains outside threshold
payments, under the stated conditional-mass hypothesis. The
cylinder construction and mass bound themselves are explicit
hypotheses here, not proved. -/
theorem early_stopping_core {c p : ℚ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hp : p < 83 / 96) :
    (c * (5308443 / 4) < (c + 1) / 2 * (5308443 / 4)
      ∧ (c + 1) / 2 * (5308443 / 4) < 5308443 / 4)
    ∧ 13 / 96 < 1 - p :=
  ⟨gain_interval_nonempty hc0 hc1, outside_proportion_gt hp⟩

end CollatzConjecture.EarlyStoppingObstruction
