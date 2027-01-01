import Mathlib.Tactic

-- 31-step lower distance, third staged slice
-- (lean-dc3552f33c67; LowerDistance31Core and
-- LowerDistanceSearchCore already landed).
-- Distinct exact coordinate-residue / band arithmetic and
-- distance interfaces with hypotheses explicit.
-- NOT established: 31-step lower distance for normalized
-- (15,-5791591), forward/reverse search, exact invariant,
-- interval-envelope checker validation.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.LowerDistanceResidueCore

theorem coordinate_residues :
    5791591 % 3 = 1 ∧ 5791591 % 9 = 1 ∧
    5791591 % 8 = 7 ∧ 5791591 % 16 = 7 ∧
    5791591 % 31 = 16 := by
  norm_num

theorem coordinate_band :
    2 ^ 22 < 5791591 ∧ 5791591 < 2 ^ 23 ∧
    15 * 386106 = 5791590 := by
  norm_num

/-- Lower-bound interface: excluding every path length
    below 31 gives distance at least 31, as a form with the
    exclusion as an explicit hypothesis. -/
theorem lower_bound_form {dist : ℕ}
    (h : ¬ dist < 31) : 31 ≤ dist := by omega

/-- Shortest-path interface: a 31-step path plus exclusion
    of shorter paths gives minimality of 31. -/
theorem minimal_31 {path : ℕ → Prop}
    (h31 : path 31) (hno : ∀ s, s < 31 → ¬ path s) :
    path 31 ∧ ∀ s, path s → 31 ≤ s := by
  refine ⟨h31, fun s hs => by
    by_contra hlt
    exact hno s (by omega) hs⟩

/-- Reverse-search interface: forward and reverse lower
    bounds at 31 agree, conjunction form only. -/
theorem orientations_agree {fwd rev : ℕ}
    (hf : 31 ≤ fwd) (hr : 31 ≤ rev) :
    31 ≤ fwd ∧ 31 ≤ rev := ⟨hf, hr⟩

end CollatzConjecture.LowerDistanceResidueCore
