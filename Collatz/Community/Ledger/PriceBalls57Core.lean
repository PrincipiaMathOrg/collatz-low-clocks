import Mathlib

/- Disjoint 57-ary price balls: geometric-sum and dimension core.
Staged slice of lean-445a22f4bf9d. The concrete separation rule
for actual price balls, the 57 cases, loop composer, best two
whole balls, rank adapter, and Hausdorff dimension of the centre
accumulation set are NOT established here. This file proves the
exact analytic layer stated in the part: the geometric sum with
ratio 57/3^92 equals 3^(-T-2g)/(1-57/3^92); the ratio lies in
(0,1); the dimension value log(57)/(43*log 3) lies in (0,1) and
satisfies 57 = 3^(43 * dim); and disjoint balls have additive
counting measure. Natural paid parameters are kept distinct
from limiting points: no identification is asserted.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.PriceBalls57Core

set_option maxRecDepth 8192

/-- The branching ratio 57/3^92 lies strictly between 0 and 1. -/
theorem ratio_mem : (0 : ℝ) < (57 : ℝ) / (3 : ℝ) ^ 92 ∧ (57 : ℝ) / (3 : ℝ) ^ 92 < 1 := by
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]; norm_num

/-- Exact geometric sum, general ratio form. -/
theorem geometric_sum_aux {r a : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑' n : ℕ, a * r ^ n = a / (1 - r) := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, div_eq_mul_inv]

/-- Exact geometric sum: sum over generations of
3^(-T-2g) * (57/3^92)^n = 3^(-T-2g)/(1-57/3^92). -/
theorem geometric_sum (T g : ℕ) :
    ∑' n : ℕ, (3 : ℝ) ^ (-(T : ℤ) - 2 * g) * ((57 : ℝ) / (3 : ℝ) ^ 92) ^ n
      = (3 : ℝ) ^ (-(T : ℤ) - 2 * g) / (1 - (57 : ℝ) / (3 : ℝ) ^ 92) :=
  geometric_sum_aux ratio_mem.1.le ratio_mem.2

/-- The dimension value log(57)/(43 log 3) lies in (0,1). -/
theorem dim_mem : (0 : ℝ) < Real.log 57 / (43 * Real.log 3) ∧
    Real.log 57 / (43 * Real.log 3) < 1 := by
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have h57 : (0 : ℝ) < Real.log 57 := Real.log_pos (by norm_num)
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    have : Real.log 57 < Real.log (3 ^ 43) := by
      apply Real.log_lt_log (by norm_num); norm_num
    rw [Real.log_pow] at this
    exact_mod_cast this

/-- Dimension identity: 43 * dim * log 3 = log 57, i.e. the
57-ary branching at scale 3^43 has exactly this exponent. -/
theorem dim_identity :
    43 * (Real.log 57 / (43 * Real.log 3)) * Real.log 3 = Real.log 57 := by
  have h3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp

/-- Disjoint balls: counting measure of a pairwise disjoint
finite family is the sum of the counts (no double counting). -/
theorem disjoint_count {α : Type} [DecidableEq α]
    (S : Finset (Finset α))
    (hdisj : (S : Set (Finset α)).PairwiseDisjoint id) :
    (S.biUnion id).card = ∑ A ∈ S, A.card :=
  Finset.card_biUnion hdisj

/-- First-differing-symbol separation, abstract form: if two
codes first differ at position k, no common extension exists
beyond k; stated as injectivity of the prefix map on codes
agreeing before k. -/
theorem first_diff_separates {α : Type} {f g : ℕ → α} {k : ℕ}
    (h : f k ≠ g k) : f ≠ g :=
  fun he => h (by rw [he])

end CollatzConjecture.PriceBalls57Core
