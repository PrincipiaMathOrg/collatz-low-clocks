import Mathlib

namespace CollatzConjecture.DiscountedDensity

/-- Exact arithmetic: `576 / 12601 < 4572 / 100000`, i.e. below
4.572 percent. Recomputed exactly, no floating point. -/
theorem threshold_lt : (576 : ℚ) / 12601 < 4572 / 100000 := by
  norm_num

/-- Discounted-density exclusion core: if the catalogue sum is
576 and `beta ≥ 12601`, then the density `576 / beta` is below
4.572 percent. The catalogue sum and the beta bound are explicit
hypotheses; certifying them is the remaining work. -/
theorem density_lt {beta : ℚ} (hbeta : 12601 ≤ beta) :
    576 / beta < 4572 / 100000 := by
  have hpos : (0 : ℚ) < beta := by linarith
  have hle : (576 : ℚ) / beta ≤ 576 / 12601 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hbeta
  linarith [threshold_lt]

/-- Density is positive whenever beta is positive. -/
theorem density_pos {beta : ℚ} (hbeta : 0 < beta) :
    0 < 576 / beta := by positivity

/-- Combined: under the beta bound the discounted density lies in
`(0, 4.572%)`, so this catalogue alone cannot reach a 4.572
percent density threshold. -/
theorem density_mem {beta : ℚ} (hbeta : 12601 ≤ beta) :
    0 < 576 / beta ∧ 576 / beta < 4572 / 100000 :=
  ⟨density_pos (by linarith), density_lt hbeta⟩

end CollatzConjecture.DiscountedDensity
