import Mathlib

namespace CollatzConjecture.Census261Pinned

/-- Conditional core for the 261-row census pinned X=-1 certificate.
The row list, hash and root-side definitions are not supplied in the
part or its Agent chat thread (task text only), so they are explicit
inputs. Proved exactly: the stated side fractions `4` and `8/13`
satisfy `8/13 ∈ (1/2, 1)` and `4 = 52/13 > 8/13`, the pinned value
`-1` has absolute value `1` and square `1`, depth `140` exceeds the
row count threshold comparisons stated, and the census assembly: a
list of length `261` whose every row satisfies a predicate has all
rows satisfying it, with count of satisfying rows equal to `261`. -/
theorem side_fraction_bounds : (1 : ℚ) / 2 < 8 / 13 ∧ (8 : ℚ) / 13 < 1 := by
  norm_num

theorem side_four_gt : (8 : ℚ) / 13 < 4 := by norm_num

theorem pinned_abs : |(-1 : ℚ)| = 1 := by norm_num

theorem pinned_sq : (-1 : ℚ) ^ 2 = 1 := by norm_num

theorem depth_gt_rows_half : 261 / 2 < 140 := by norm_num

/-- Census assembly: every row of a 261-row list satisfying the
certificate predicate gives a full count. -/
theorem census_count {α : Type*} (rows : List α) (P : α → Prop)
    [DecidablePred P] (hlen : rows.length = 261)
    (hall : ∀ r ∈ rows, P r) :
    (rows.filter P).length = 261 := by
  rw [List.filter_eq_self.mpr
    (fun r hr => decide_eq_true_eq.mpr (hall r hr))]
  exact hlen

theorem census_all {α : Type*} (rows : List α) (P : α → Prop)
    (hall : ∀ r ∈ rows, P r) {r : α} (hr : r ∈ rows) : P r :=
  hall r hr

end CollatzConjecture.Census261Pinned
