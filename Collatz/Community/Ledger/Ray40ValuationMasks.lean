import Mathlib

/-!
# Ray40 valuation-mask union: exact arithmetic core

Exact arithmetic for the stated mask counts (m10 union:
`s28: 902/1024, s26: 887/1024, s29: 816/1024, s31: 730/1024,
s23: 724/1024`; synchronous merger mask depth 12: `149/4096`),
their complements and ordering, the residual form `27n + 13`
congruences, and the half relations `F_L = 3 F_U + 1` /
`F_U = 3 F_L + 1` arithmetic (each forces the other side's residue
and the two cannot hold simultaneously unless degenerate).

Explicitly NOT established: the exact graph computation producing
the mask counts, donor criterion/payment instantiation, Source /
notPurchased / three-gate guards, or either open step.
-/

namespace CollatzConjecture.Ray40ValuationMasks

/-- Mask counts and complements (exact). -/
theorem mask_complements :
    1024 - 902 = 122 ∧ 1024 - 887 = 137 ∧ 1024 - 816 = 208 ∧
    1024 - 730 = 294 ∧ 1024 - 724 = 300 ∧ 4096 - 149 = 3947 := by
  norm_num

/-- Mask ordering: s28 densest, then s26, s29, s31, s23. -/
theorem mask_ordering : 724 < 730 ∧ 730 < 816 ∧ 816 < 887 ∧ 887 < 902 ∧
    902 < 1024 := by norm_num

/-- Each stated mask covers more than two thirds of its `1024`
classes; the synchronous merger mask covers less than `1/27` of
`4096` (exact cross-multiplication). -/
theorem mask_density_bounds :
    3 * 724 > 2 * 1024 ∧ 3 * 902 > 2 * 1024 ∧ 27 * 149 < 4096 := by
  norm_num

/-- Union bound form: if five masks in a `1024`-class universe have
the stated sizes, the union has size at most `1024` and at least
`902` (largest single mask), as pure cardinal arithmetic. -/
theorem union_bounds {u : ℕ} (h1 : 902 ≤ u) (h2 : u ≤ 1024) :
    902 ≤ u ∧ u ≤ 1024 ∧ 1024 - u ≤ 122 := ⟨h1, h2, by omega⟩

/-- Residual form `27n + 13`: residue mod `27` and mod `9`. -/
theorem residual_form (n : ℕ) :
    (27 * n + 13) % 27 = 13 ∧ (27 * n + 13) % 9 = 4 ∧
    (27 * n + 13) % 3 = 1 := by
  refine ⟨by omega, by omega, by omega⟩

/-- Half relation `F_L = 3 F_U + 1` forces `F_L ≡ 1 (mod 3)` and
`F_L > F_U` unless degenerate; symmetric for the other orientation. -/
theorem half_relation {FL FU : ℕ} (h : FL = 3 * FU + 1) :
    FL % 3 = 1 ∧ FU < FL := by
  constructor <;> omega

theorem half_relation' {FL FU : ℕ} (h : FU = 3 * FL + 1) :
    FU % 3 = 1 ∧ FL < FU := by
  constructor <;> omega

/-- The two half orientations cannot hold simultaneously. -/
theorem half_exclusive {FL FU : ℕ} (h1 : FL = 3 * FU + 1)
    (h2 : FU = 3 * FL + 1) : False := by omega

/-- Donor congruence from the criterion: `H ≡ 2098 (mod 2304)`
implies `H ≡ 1 (mod 9)` and `H` is even but not divisible by `4`
(`2098 = 2 * 1049`, `1049` odd). -/
theorem donor_congruence {H : ℕ} (h : H % 2304 = 2098) :
    H % 9 = 1 ∧ H % 2 = 0 ∧ H % 4 = 2 := by
  refine ⟨by omega, by omega, by omega⟩

/-- Valuation parameter range arithmetic: `s < 32` with the stated
mask values `s ∈ {23, 26, 28, 29, 31}` all satisfy `22 ≤ s ≤ 31`. -/
theorem s_range {s : ℕ} (hs : s ∈ ({23, 26, 28, 29, 31} : Finset ℕ)) :
    22 ≤ s ∧ s ≤ 31 ∧ s < 32 := by
  fin_cases hs <;> norm_num

end CollatzConjecture.Ray40ValuationMasks
