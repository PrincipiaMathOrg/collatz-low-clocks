import Mathlib

namespace CollatzConjecture.ThreeViaExclusion

/-- Exact recomputation: the depth-3 threshold is `18 * 2^20`. -/
theorem threshold_eq : 18874368 = 18 * 2 ^ 20 := by norm_num

/-- Depth-cap exclusion core: if every path of depth at least 3
forces `B ≥ 18874368` (coefficient minima plus nondecrease, as an
explicit hypothesis), and SparsePrior gives `B < 18874368`, then
the depth is at most 2. The deep three-via case is excluded. -/
theorem depth_le_two {depth B : ℕ}
    (hdeep : 3 ≤ depth → 18874368 ≤ B)
    (hsparse : B < 18874368) :
    depth ≤ 2 := by
  by_contra h
  push Not at h
  exact absurd (hdeep h) (by omega)

/-- Required-size equation arithmetic: `64 * 9 * small =
81 * owner - 18`, written without truncated subtraction as
`576 * small + 18 = 81 * owner`, forces `owner` even.
Exact: `64 * 9 = 576`, and `576 * small + 18` is even while
`81 * owner` has the parity of `owner`. -/
theorem owner_even {small owner : ℕ}
    (h : 576 * small + 18 = 81 * owner) :
    ∃ k, owner = 2 * k := by
  have hmod : owner % 2 = 0 := by omega
  exact ⟨owner / 2, by omega⟩

/-- The size equation also bounds `small` in terms of `owner`:
`576 * small < 81 * owner`, i.e. `small / owner < 81 / 576 =
9 / 64` whenever `owner > 0` (stated multiplicatively). -/
theorem small_lt {small owner : ℕ}
    (h : 576 * small + 18 = 81 * owner) :
    576 * small < 81 * owner := by omega

/-- Combined core: depth at most 2 under SparsePrior, with the
required-size parity constraint. Graph definitions, coefficient
minima, and SparsePrior itself are explicit hypotheses. -/
theorem three_via_core {depth B small owner : ℕ}
    (hdeep : 3 ≤ depth → 18874368 ≤ B)
    (hsparse : B < 18874368)
    (hsize : 576 * small + 18 = 81 * owner) :
    depth ≤ 2 ∧ ∃ k, owner = 2 * k :=
  ⟨depth_le_two hdeep hsparse, owner_even hsize⟩

end CollatzConjecture.ThreeViaExclusion
