import Mathlib.Tactic

-- Ramanujan path-pair, eighth staged slice
-- (lean-533e12b257e2; seven prior Ramanujan slices landed).
-- Distinct alpha values and ball-excess interfaces.
-- NOT established: identification with B_s*v_s(H,u),
-- concrete f_s unfolding, Ramanujan-sum evaluation,
-- S_s <= 0.15, E_s <= 9/7, Shield Q(B).
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.RamanujanBallCore

open Finset

noncomputable def alpha (i : ℕ) : ℝ := (1 / 4) * (3 / 4 : ℝ) ^ i

theorem alpha_eleven : alpha 11 = 177147 / 16777216 := by
  unfold alpha; norm_num

theorem alpha_twelve : alpha 12 = 531441 / 67108864 := by
  unfold alpha; norm_num

theorem alpha_sum_eight :
    ∑ i ∈ range 8, alpha i = 58975 / 65536 := by
  norm_num [sum_range_succ, alpha]

/-- Alpha positivity form. -/
theorem alpha_pos (n : ℕ) : 0 < alpha n := by
  unfold alpha
  positivity

/-- Ball-excess bound composition: excess at most 9/7 and
    9/7 at most 2 gives excess at most 2, as a form. -/
theorem excess_bound_form {excess : ℝ}
    (h : excess ≤ 9 / 7) :
    excess ≤ 2 := by
  linarith

/-- Claim A/B joint form with both bounds explicit. -/
theorem claimAB_form {a b : ℝ}
    (ha : a ≤ 15 / 100) (hb : b ≤ 1) :
    a ≤ 15 / 100 ∧ b ≤ 1 :=
  ⟨ha, hb⟩

/-- Identification transitivity form. -/
theorem ident_trans_form {x y z : ℝ}
    (h1 : x = y) (h2 : y = z) :
    x = z :=
  h1.trans h2

end CollatzConjecture.RamanujanBallCore
