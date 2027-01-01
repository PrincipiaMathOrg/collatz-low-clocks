import Mathlib.Tactic

-- 19,683-helper Slice forest, second staged slice
-- (lean-c89a5f345182; first slice SliceForestCore landed
-- check dfc5f6c0dca24b659abe17017574e2e3).
-- Exact affine/depth arithmetic from the part statement and
-- abstract depth-65-to-90 closure transfer forms.
-- NOT established: actual 19,683-helper forest, all-prefix
-- depth-90 closure, depth-65 Interior form sufficiency,
-- Shield budget, global/low-byte counts, held-out branch.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.SliceForestDepthCore

/-- The Slice affine family B(u) from the part statement. -/
def buyerB (u : ℕ) : ℕ := 1192762830610 + 2348273369088 * u

theorem buyerB_values :
    buyerB 0 = 1192762830610 ∧ buyerB 1 = 3541036199698 := by
  norm_num [buyerB]

theorem buyerB_mono {u v : ℕ} (h : u ≤ v) :
    buyerB u ≤ buyerB v := by
  unfold buyerB
  omega

theorem helper_partition :
    19683 = 3 * 6561 ∧ 6561 = 3 ^ 8 ∧ 65 < 90 := by
  norm_num

/-- Interior form coordinates are both even, as stated. -/
theorem interior_even :
    21081799806262481458 % 2 = 0 ∧
    41505174165846491136 % 2 = 0 := by
  norm_num

/-- Depth transfer: closure by depth 65 implies closure by
    depth 90 for every prefix. -/
theorem closure_65_to_90 {Prefix : Type*}
    (closesBy : Prefix → ℕ → Prop)
    (mono : ∀ p d e, d ≤ e → closesBy p d → closesBy p e)
    (h65 : ∀ p, closesBy p 65) (p : Prefix) :
    closesBy p 90 :=
  mono p 65 90 (by norm_num) (h65 p)

/-- Whole-forest form: every helper funded and every prefix
    closed by 90 gives the conjunction, kept distinct from
    individual price/transport proofs. -/
theorem forest_conjunction {Prefix Helper : Type*}
    (funded : Helper → Prop) (closes90 : Prefix → Prop)
    (hf : ∀ h, funded h) (hc : ∀ p, closes90 p) :
    (∀ h, funded h) ∧ ∀ p, closes90 p :=
  ⟨hf, hc⟩

end CollatzConjecture.SliceForestDepthCore
