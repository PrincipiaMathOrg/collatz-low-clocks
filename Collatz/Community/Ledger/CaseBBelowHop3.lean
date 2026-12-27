import Mathlib.Tactic

namespace CollatzConjecture.CaseBBelowHop3

/-- Case-b threshold core: `x < y < B` excludes the residual
    alternative `B < x`. Identification with nodes 87/97 hop data
    (note n-9dd32f5abc) is an explicit unproved input. -/
theorem not_residual_of_below {x y B : ℤ} (hxy : x < y) (hyB : y < B) :
    ¬ B < x := by omega

/-- Threshold window: `7 ≤ N ≤ 14` gives `N < 15` and `6 < N`, and
    the hop-3 offset `N - 3` lies in `[4, 11]`. -/
theorem threshold_window {N : ℤ} (h1 : 7 ≤ N) (h2 : N ≤ 14) :
    6 < N ∧ N < 15 ∧ 4 ≤ N - 3 ∧ N - 3 ≤ 11 := by omega

/-- Combined case-b statement: below-threshold ordering plus the
    N-window yields non-residual and window bounds. -/
theorem case_b_below_hop3 {x y B N : ℤ}
    (hxy : x < y) (hyB : y < B) (h1 : 7 ≤ N) (h2 : N ≤ 14) :
    ¬ B < x ∧ 4 ≤ N - 3 ∧ N - 3 ≤ 11 :=
  ⟨not_residual_of_below hxy hyB, (threshold_window h1 h2).2.2⟩

end CollatzConjecture.CaseBBelowHop3
