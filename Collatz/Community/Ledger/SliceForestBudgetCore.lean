import Mathlib.Tactic

-- 19,683-helper Slice forest, fifth staged slice
-- (lean-c89a5f345182; SliceForestCore, SliceForestDepthCore,
-- SliceForestResidueCore, SliceForestTreeCore landed).
-- Distinct exact B(u) residue arithmetic and budget/rank
-- interfaces with hypotheses explicit.
-- NOT established: actual 19,683-helper forest, all-prefix
-- depth-90 closure, Interior depth-65 sufficiency, Shield
-- budget, global/low-byte counts, held-out branch.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.SliceForestBudgetCore

def buyerB (u : ℕ) : ℕ := 1192762830610 + 2348273369088 * u

theorem buyerB_two : buyerB 2 = 5889309568786 := by
  norm_num [buyerB]

/-- Fixed residues of B(u): the slope is divisible by 27
    and by 256, so these residues are independent of u. -/
theorem buyerB_fixed_residues (u : ℕ) :
    buyerB u % 27 = 19 ∧ buyerB u % 64 = 18 ∧
    buyerB u % 128 = 18 ∧ buyerB u % 256 = 18 ∧
    buyerB u % 1024 = 786 := by
  unfold buyerB
  omega

theorem slope_divisibility :
    2348273369088 % 27 = 0 ∧ 2348273369088 % 256 = 0 ∧
    2348273369088 = 256 * 9172942848 := by
  norm_num

/-- Shield-budget interface: if each of the 19,683 helpers
    costs at most c and the budget covers 19683 * c, the
    total cost fits the budget. Both inputs explicit. -/
theorem budget_fits {total c budget : ℕ}
    (htotal : total ≤ 19683 * c)
    (hbudget : 19683 * c ≤ budget) :
    total ≤ budget :=
  le_trans htotal hbudget

/-- Rank-reduction interface: a depth-90 rank bounded by
    the depth-65 rank plus the 25-step gap, as a form with
    the bound explicit. -/
theorem rank_gap_form {rank65 rank90 : ℕ}
    (h : rank90 ≤ rank65 + 25) :
    rank90 - rank65 ≤ 25 := by omega

/-- Held-out branch interface: closure of every non-held-out
    prefix plus closure of the held-out branch gives closure
    of all prefixes, as a form only. -/
theorem held_out_form {Prefix : Type*}
    {closed : Prefix → Prop} {heldOut : Prefix}
    (hothers : ∀ p, p ≠ heldOut → closed p)
    (hheld : closed heldOut) (p : Prefix) :
    closed p := by
  by_cases hp : p = heldOut
  · rw [hp]; exact hheld
  · exact hothers p hp

end CollatzConjecture.SliceForestBudgetCore
