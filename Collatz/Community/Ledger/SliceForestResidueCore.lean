import Mathlib.Tactic

-- 19,683-helper Slice forest, third staged slice
-- (lean-c89a5f345182; SliceForestCore and
-- SliceForestDepthCore already landed).
-- Distinct exact residue / injectivity arithmetic for B(u)
-- and the stated Interior form coordinates.
-- NOT established: actual 19,683-helper forest, all-prefix
-- depth-90 closure, Interior depth-65 sufficiency, Shield
-- budget, global/low-byte counts, held-out branch.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.SliceForestResidueCore

def buyerB (u : ℕ) : ℕ := 1192762830610 + 2348273369088 * u

theorem buyerB_residues (u : ℕ) :
    buyerB u % 2 = 0 ∧ buyerB u % 3 = 1 ∧
    buyerB u % 4 = 2 ∧ buyerB u % 9 = 1 ∧
    buyerB u % 32 = 18 := by
  unfold buyerB
  omega

theorem buyerB_strictMono : StrictMono buyerB := by
  intro a b hab
  unfold buyerB
  omega

theorem buyerB_injective : Function.Injective buyerB :=
  buyerB_strictMono.injective

theorem interior_residues :
    21081799806262481458 % 3 = 1 ∧
    41505174165846491136 % 3 = 0 ∧
    21081799806262481458 % 9 = 1 ∧
    41505174165846491136 % 9 = 0 := by
  norm_num

/-- Depth-gap form: closure by 65 is a 25-step improvement
    over closure by 90, exact arithmetic only. -/
theorem depth_gap : 90 - 65 = 25 ∧ 65 + 25 = 90 := by
  norm_num

/-- Rank-reduction interface: a rank bound at depth 65 with
    monotone depth transfer gives the bound at depth 90
    (hypotheses explicit). -/
theorem rank_transfer {rank : ℕ → ℕ}
    (hmono : ∀ d e, d ≤ e → rank e ≤ rank d)
    (h65 : rank 65 ≤ 65) :
    rank 90 ≤ 65 :=
  le_trans (hmono 65 90 (by norm_num)) h65

end CollatzConjecture.SliceForestResidueCore
