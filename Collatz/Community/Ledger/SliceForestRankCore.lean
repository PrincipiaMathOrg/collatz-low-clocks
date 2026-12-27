import Mathlib.Tactic

-- 19,683-helper Slice forest, seventh staged slice
-- (lean-c89a5f345182; six prior SliceForest slices landed).
-- Distinct exact B(u) arithmetic and rank interfaces with
-- hypotheses explicit.
-- NOT established: actual 19,683-helper forest, all-prefix
-- depth-90 closure, Interior depth-65 sufficiency, Shield
-- budget, global/low-byte counts, held-out branch.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.SliceForestRankCore

def buyerB (u : ℕ) : ℕ := 1192762830610 + 2348273369088 * u

theorem buyerB_four : buyerB 4 = 10585856306962 := by
  norm_num [buyerB]

/-- Fixed residue mod 8192 (slope divisible by 8192) and
    exact small-modulus values at u = 0. -/
theorem buyerB_rank_residues (u : ℕ) :
    buyerB u % 8192 = 3858 := by
  unfold buyerB
  omega

theorem buyerB_zero_residues :
    buyerB 0 % 11 = 10 ∧ buyerB 0 % 13 = 0 ∧
    buyerB 0 % 17 = 11 ∧ buyerB 0 % 19 = 14 ∧
    buyerB 0 % 23 = 18 ∧ buyerB 0 % 31 = 8 := by
  norm_num [buyerB]

theorem helper_rank_counts :
    19683 * 2 = 39366 ∧ 19683 = 9 * 2187 ∧
    2187 = 3 ^ 7 := by
  norm_num

/-- Rank-reduction interface: a rank at depth 90 bounded by
    the depth-65 rank, transported through an explicit
    comparison. Form only. -/
theorem rank_reduction_form {rank65 rank90 bound : ℕ}
    (h90 : rank90 ≤ rank65) (h65 : rank65 ≤ bound) :
    rank90 ≤ bound :=
  le_trans h90 h65

/-- Callback interface: forest closure plus the explicit
    callback implication gives the callback conclusion.
    The implication is the unproved input. -/
theorem callback_form {forest callback : Prop}
    (hforest : forest)
    (himp : forest → callback) :
    callback :=
  himp hforest

/-- Whole-forest vs individual-price separation form: both
    statements jointly, neither derived from the other. -/
theorem separation_form {forest price : Prop}
    (hforest : forest) (hprice : price) :
    forest ∧ price :=
  ⟨hforest, hprice⟩

end CollatzConjecture.SliceForestRankCore
