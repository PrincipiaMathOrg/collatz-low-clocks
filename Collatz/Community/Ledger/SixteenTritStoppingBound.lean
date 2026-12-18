import Mathlib

namespace CollatzConjecture.SixteenTritStoppingBound

/-- Sixteen-trit stopping bound core (conditional interface): if the
count ratio is bounded by the stated constant (explicit hypothesis
`hbound`, from the stopping induction in the cited note), then the
ratio is < 1; exact constant arithmetic. Identifying U/Fits witness
count with `ratio` and proving `hbound` are unproved. -/
theorem sixteen_trit_bound {ratio : ℝ}
    (hbound : ratio ≤ (16 * 3 ^ 16 / 5308443 ^ 2 : ℝ) *
      (17717604624649926 / 4 ^ 42 + 4 / (3 * 4 ^ 18) +
        2 / (3 ^ 16 * 2 ^ 18))) :
    ratio < 1 := by
  have hconst : (16 * 3 ^ 16 / 5308443 ^ 2 : ℝ) *
      (17717604624649926 / 4 ^ 42 + 4 / (3 * 4 ^ 18) +
        2 / (3 ^ 16 * 2 ^ 18)) < 1 := by norm_num
  exact lt_of_le_of_lt hbound hconst

end CollatzConjecture.SixteenTritStoppingBound
