import Mathlib.Tactic

-- 19,683-helper Slice forest, sixth staged slice
-- (lean-c89a5f345182; SliceForestCore, SliceForestDepthCore,
-- SliceForestResidueCore, SliceForestTreeCore,
-- SliceForestBudgetCore landed).
-- Distinct exact residue/count arithmetic and coverage
-- interfaces with hypotheses explicit.
-- NOT established: actual 19,683-helper forest, all-prefix
-- depth-90 closure, Interior depth-65 sufficiency, Shield
-- budget, global/low-byte counts, held-out branch.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.SliceForestCountCore

def buyerB (u : ℕ) : ℕ := 1192762830610 + 2348273369088 * u

/-- Fixed small residues of B(u): slope divisible by 9 and
    by 512, so these are independent of u. -/
theorem buyerB_count_residues (u : ℕ) :
    buyerB u % 3 = 1 ∧ buyerB u % 9 = 1 ∧
    buyerB u % 32 = 18 ∧ buyerB u % 512 = 274 ∧
    buyerB u % 2048 = 1810 ∧ buyerB u % 4096 = 3858 := by
  unfold buyerB
  omega

theorem buyerB_one_three :
    buyerB 1 = 3541036199698 ∧ buyerB 3 = 8237582937874 := by
  norm_num [buyerB]

/-- Helper-count splitting: 19,683 = 3^9 splits into three
    equal 6,561-helper groups, and 6,561 = 3^8. -/
theorem helper_split :
    19683 = 3 * 6561 ∧ 6561 = 3 ^ 8 ∧ 19683 - 6561 = 13122 := by
  norm_num

/-- Interior form residues at moduli not used before. -/
theorem interior_count_residues :
    21081799806262481458 % 9 = 1 ∧
    21081799806262481458 % 1024 = 562 ∧
    41505174165846491136 % 27 = 9 ∧
    41505174165846491136 % 1024 = 0 := by
  norm_num

/-- Coverage-count interface: covered plus held-out equals
    the total, and the held-out count is positive, so the
    covered count is strictly below the total. Form only;
    the actual counts are explicit hypotheses. -/
theorem coverage_count_form {covered heldOut total : ℕ}
    (hsum : covered + heldOut = total)
    (hpos : 0 < heldOut) :
    covered < total ∧ total - covered = heldOut := by
  omega

/-- Depth-window interface: closure at some depth in the
    window [65, 90] gives closure by depth 90, as a form
    with monotonicity explicit. -/
theorem depth_window_form {closesBy : ℕ → Prop}
    (hmono : ∀ d e, d ≤ e → closesBy d → closesBy e)
    {d : ℕ} (h65 : 65 ≤ d) (h90 : d ≤ 90)
    (hclose : closesBy d) :
    closesBy 90 :=
  hmono d 90 h90 hclose

/-- Price-transport interface: a price bound transported
    through two explicit comparisons. Form only. -/
theorem price_transport_form {price mid budget : ℕ}
    (h1 : price ≤ mid) (h2 : mid ≤ budget) :
    price ≤ budget :=
  le_trans h1 h2

end CollatzConjecture.SliceForestCountCore
