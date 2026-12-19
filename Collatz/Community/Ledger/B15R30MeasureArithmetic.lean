import Mathlib

/- Exact B15 r=30 measure-refutation arithmetic from n-0db9ec4387.

Arithmetic only: no enumeration claim is formalized here. The hit-tuple
counts `N_r` for `r = 24, ..., 30` are `(1, 1, 2, 9, 30, 123, 198)`; each
tuple at level `r` forbids relative measure `3^(23-r)`. -/
namespace CollatzConjecture.B15R30MeasureArithmetic

/-- Hit-tuple counts `N_r` at levels `r = 24, ..., 30` (0 elsewhere). -/
def tupleN (r : ℕ) : ℕ :=
  if r = 24 then 1
  else if r = 25 then 1
  else if r = 26 then 2
  else if r = 27 then 9
  else if r = 28 then 30
  else if r = 29 then 123
  else if r = 30 then 198
  else 0

/-- Partial tuple measure sum through `r = 29`: `224/243`. -/
theorem tuple_sum_29 :
    (∑ i ∈ Finset.range 6, (tupleN (24 + i) : ℚ) / 3 ^ (i + 1)) = 224 / 243 := by
  norm_num [Finset.sum_range_succ, tupleN]

/-- Full tuple measure sum through `r = 30`: `82/81`. -/
theorem tuple_sum_30 :
    (∑ i ∈ Finset.range 7, (tupleN (24 + i) : ℚ) / 3 ^ (i + 1)) = 82 / 81 := by
  norm_num [Finset.sum_range_succ, tupleN]

/-- The measure criterion fails: the tuple sum exceeds `1`. -/
theorem tuple_sum_gt_one :
    1 < ∑ i ∈ Finset.range 7, (tupleN (24 + i) : ℚ) / 3 ^ (i + 1) := by
  rw [tuple_sum_30]
  norm_num

/-- The excess over `1` is exactly `1/81`. -/
theorem tuple_sum_excess :
    (∑ i ∈ Finset.range 7, (tupleN (24 + i) : ℚ) / 3 ^ (i + 1)) - 1 = 1 / 81 := by
  rw [tuple_sum_30]
  norm_num

/-- The `r = 30` term alone is `198/2187 = 22/243`. -/
theorem term_r30 : (tupleN 30 : ℚ) / 3 ^ 7 = 22 / 243 := by
  norm_num [tupleN]

/-- Depth-19 survivors `225` of `729` lift to `675` of `2187` extensions;
both shares equal `25/81`. -/
theorem lift_share : (225 : ℚ) / 729 = 25 / 81 ∧ (675 : ℚ) / 2187 = 25 / 81 := by
  norm_num

/-- `64` of the `184` hit extensions lie in surviving branches, leaving
`675 - 64 = 611` survivors of `2187` at depth 20. -/
theorem survivor_count : 675 - 64 = 611 := rfl

/-- Survivor share at depth 20 is `611/2187`. -/
theorem survivor_share : (611 : ℚ) / 2187 = (611 / 675) * (25 / 81) := by
  norm_num

/-- The depth-20 decay factor `611/675` is below `1`. -/
theorem decay_lt_one : (611 : ℚ) / 675 < 1 := by
  norm_num

/-- The previous step's decay factor was `5/6` (from `10/27` to `25/81`). -/
theorem decay_prev : (25 : ℚ) / 81 = (5 / 6) * (10 / 27) := by
  norm_num

/-- Decay slowed at depth 20: `5/6 < 611/675` (the factor moved toward `1`). -/
theorem decay_slowed : (5 : ℚ) / 6 < 611 / 675 := by
  norm_num

/-- The survivor share strictly decreased from depth 19 to depth 20. -/
theorem survivor_share_lt : (611 : ℚ) / 2187 < 25 / 81 := by
  norm_num

end CollatzConjecture.B15R30MeasureArithmetic
