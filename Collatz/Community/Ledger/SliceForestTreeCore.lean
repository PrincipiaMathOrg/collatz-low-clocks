import Mathlib.Tactic

-- 19,683-helper Slice forest, fourth staged slice
-- (lean-c89a5f345182; SliceForestCore, SliceForestDepthCore,
-- and SliceForestResidueCore already landed).
-- Distinct exact slope/tree/residue arithmetic for B(u) and the
-- stated Interior form, plus a least-closing-depth interface.
-- NOT established: actual 19,683-helper forest, all-prefix
-- depth-90 closure, Interior depth-65 sufficiency, Shield
-- budget, global/low-byte counts, held-out branch.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.SliceForestTreeCore

def buyerB (u : ℕ) : ℕ := 1192762830610 + 2348273369088 * u

/-- The affine slope has the exact stated prime-power form. -/
theorem slope_factor : 2348273369088 = 2 ^ 30 * 3 ^ 7 := by
  norm_num

/-- Since the slope vanishes modulo 576 and 729, every value
    of the Slice family has these fixed residues. -/
theorem buyerB_fixed_residues (u : ℕ) :
    buyerB u % 576 = 82 ∧ buyerB u % 729 = 694 := by
  unfold buyerB
  omega

/-- Consecutive Slice values differ by exactly the slope. -/
theorem buyerB_step (u : ℕ) :
    buyerB (u + 1) = buyerB u + 2348273369088 := by
  unfold buyerB
  ring

/-- A full ternary tree with 3^9 leaves has 9,841 internal
    nodes and 29,524 nodes in total (exact counts only;
    this does not construct the stated helper forest). -/
theorem ternary_tree_counts :
    19683 = 3 ^ 9 ∧ (3 ^ 9 - 1) / 2 = 9841 ∧
    19683 + 9841 = 29524 := by
  norm_num

/-- The two stated Interior coordinates have gcd exactly 2. -/
theorem interior_gcd_pair :
    Nat.gcd 21081799806262481458 41505174165846491136 = 2 := by
  decide

/-- Least-depth interface: if some depth at most 90 closes a
    prefix, there is a least closing depth, also at most 90.
    The closing predicate itself is an explicit hypothesis. -/
theorem least_closing_depth {closesAt : ℕ → Prop}
    (h : ∃ d, d ≤ 90 ∧ closesAt d) :
    ∃ d, d ≤ 90 ∧ closesAt d ∧
      ∀ e, closesAt e → d ≤ e := by
  classical
  obtain ⟨d, hd90, hd⟩ := h
  refine ⟨Nat.find ⟨d, hd⟩, ?_, Nat.find_spec ⟨d, hd⟩, ?_⟩
  · exact le_trans (Nat.find_min' ⟨d, hd⟩ hd) hd90
  · intro e he
    exact Nat.find_min' ⟨d, hd⟩ he

/-- If the Interior form closes by depth 65 (hypothesis),
    the least closing depth is at most 65, hence at most 90. -/
theorem least_depth_of_65 {closesAt : ℕ → Prop}
    (h65 : closesAt 65) :
    ∃ d, d ≤ 65 ∧ closesAt d ∧
      ∀ e, closesAt e → d ≤ e := by
  classical
  refine ⟨Nat.find ⟨65, h65⟩, ?_, Nat.find_spec ⟨65, h65⟩, ?_⟩
  · exact Nat.find_min' ⟨65, h65⟩ h65
  · intro e he
    exact Nat.find_min' ⟨65, h65⟩ he

end CollatzConjecture.SliceForestTreeCore
