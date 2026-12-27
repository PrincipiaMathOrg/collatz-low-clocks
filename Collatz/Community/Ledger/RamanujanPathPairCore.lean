import Mathlib.Tactic

-- Ramanujan path-pair, seventh staged slice
-- (lean-533e12b257e2; six prior Ramanujan slices landed).
-- Distinct alpha values and path-pair interfaces.
-- NOT established: identification with B_s*v_s(H,u),
-- concrete f_s unfolding, Ramanujan-sum evaluation,
-- S_s <= 0.15, E_s <= 9/7, Shield Q(B).
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.RamanujanPathPairCore

open Finset

noncomputable def alpha (i : ℕ) : ℝ := (1 / 4) * (3 / 4 : ℝ) ^ i

theorem alpha_nine : alpha 9 = 19683 / 1048576 := by
  unfold alpha; norm_num

theorem alpha_ten : alpha 10 = 59049 / 4194304 := by
  unfold alpha; norm_num

theorem alpha_sum_seven :
    ∑ i ∈ range 7, alpha i = 14197 / 16384 := by
  norm_num [sum_range_succ, alpha]

/-- Alpha ratio form: successive alpha values scale by 3/4. -/
theorem alpha_ratio (n : ℕ) :
    alpha (n + 1) = (3 / 4 : ℝ) * alpha n := by
  unfold alpha
  rw [pow_succ]
  ring

/-- Path-pair interface: paired paths with equal weights give
    twice one weight, as a form. -/
theorem path_pair_form {w1 w2 : ℝ}
    (h : w1 = w2) :
    w1 + w2 = 2 * w1 := by
  rw [h]; ring

/-- Ball-excess strict form: a strict Claim B bound plus the
    excess bound jointly, both explicit. -/
theorem claimB_strict_form {bound excess : ℝ}
    (hbound : bound < 1) (hexcess : excess ≤ 9 / 7) :
    bound < 1 ∧ excess ≤ 9 / 7 :=
  ⟨hbound, hexcess⟩

/-- Shield interface: Q(B) bound from an explicit implication
    and excess input. Form only. -/
theorem shield_form {excess q : ℝ}
    (hexcess : excess ≤ 9 / 7)
    (himp : excess ≤ 9 / 7 → q ≤ 1) :
    q ≤ 1 :=
  himp hexcess

end CollatzConjecture.RamanujanPathPairCore
