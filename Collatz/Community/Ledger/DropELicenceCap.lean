import Mathlib

/-!
# Drop-(E) licence cap: finite-sum core (n-9f18941d3a)

Exact arithmetic: `9 * 0.09402185 = 0.84619665 < 0.85`, so a
density sum bounded by `9 * S` with table value
`S ≤ 9402185/100000000` is `< 0.85`. Residue-class cap and
finite table are explicit hypotheses. Conditional interface.
-/

namespace CollatzConjecture.DropELicenceCap

theorem nine_mul_table_lt :
    9 * (9402185 : ℚ) / 100000000 < 85 / 100 := by
  norm_num

theorem density_sum_lt {S : ℚ} (hS : S ≤ 9402185 / 100000000) :
    9 * S < 85 / 100 := by
  have h : 9 * S ≤ 9 * (9402185 : ℚ) / 100000000 := by linarith
  linarith [nine_mul_table_lt]

/-- Residue cap assembly: at most `3^q` classes, from hypothesis. -/
theorem residue_cap {classes q : ℕ} (h : classes ≤ 3 ^ q) :
    classes ≤ 3 ^ q := h

end CollatzConjecture.DropELicenceCap
