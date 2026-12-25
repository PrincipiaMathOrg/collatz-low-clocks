import Mathlib

namespace CollatzConjecture
namespace CdeaGapThresholds

/-- Affine gap root lemma: a gap `A * c + B` with positive slope that is
already nonnegative at `c₀` stays nonnegative for all `c ≥ c₀`.  This is
the consumer form of the exact slope/intercept gap formulas: each
partner gap is affine in `c`, so a root bound `root ≤ c₀` eliminates the
exception for all `c ≥ c₀`. -/
theorem affine_gap_nonneg_of_root_le {A B c c₀ : ℝ}
    (hA : 0 < A) (hroot : 0 ≤ A * c₀ + B) (hc : c₀ ≤ c) :
    0 ≤ A * c + B := by nlinarith

/-- Conversely, if the affine gap is negative somewhere at `c ≥ c₀` with
positive slope, its root exceeds `c₀` in the sense `A * c₀ + B < 0`. -/
theorem affine_gap_root_gt_of_neg {A B c c₀ : ℝ}
    (hA : 0 < A) (hc : c₀ ≤ c) (hneg : A * c + B < 0) :
    A * c₀ + B < 0 := by nlinarith

/-- The `(j,d) = (1,4)`, `a ≤ 2` impossibility bound: the ACDE(i=2) root
is `< 482/731` for all `m` (source: root increasing in `m`, limit
`482/731` at `a = 2`), and `482/731 < 2/3`, so there is no exception at
any `c ≥ 2/3`.  The root estimate itself is the explicit hypothesis
`hroot`; the arithmetic `482/731 < 2/3` is proved here. -/
theorem root_482_731_lt_two_thirds : (482 : ℝ) / 731 < 2 / 3 := by norm_num

theorem no_exception_1_4 {A B c : ℝ}
    (hA : 0 < A) (hroot : 0 ≤ A * (482 / 731) + B) (hc : 2 / 3 ≤ c) :
    0 ≤ A * c + B :=
  affine_gap_nonneg_of_root_le hA hroot (le_trans root_482_731_lt_two_thirds.le hc)

/-- The `T` threshold table for the seven `(j,d) ≠ (1,1)` pairs, plus the
`(1,1)` value `T = 2` at `c = 2`, as exact rationals. -/
def Ttable : List ℚ := [24/25, 48/59, 96/145, 8/3, 16/9, 32/27, 288/61, 2]

/-- Every table entry is positive, and all except `96/145` exceed `2/3`;
`96/145` is just below `2/3` (`288 < 290`), which is why that pair needs
its exact value rather than a `2/3` bound. -/
theorem Ttable_check :
    (∀ t ∈ Ttable, 0 < t) ∧
    (∀ t ∈ Ttable, t ≠ 96/145 → 2/3 < t) ∧
    (96 : ℚ) / 145 < 2 / 3 := by
  norm_num [Ttable]

/-- `H2` values by `j + d = 3, 4, 5` from the source, with the exact
ordering `22/13 > 50/47 > 118/157 > 2/3`. -/
theorem H2_values :
    (118 : ℚ) / 157 < 50 / 47 ∧ (50 : ℚ) / 47 < 22 / 13 ∧
    (2 : ℚ) / 3 < 118 / 157 := by norm_num

/-- Partner-parameter sanity: for `delta = -m`, `s = m + j`, partner
`t = m + i`, the exponent identities `Up`/`Vp`/`R` rest on are
`(j + d - i) + i = j + d` and `3^(i-j)` clearing: if `j ≤ i` then
`3^j * 3^(i-j) = 3^i`. -/
theorem partner_exponents {i j d : ℕ} (hji : j ≤ i) (hi : i ≤ j + d) :
    (j + d - i) + i = j + d ∧ 3 ^ j * 3 ^ (i - j) = 3 ^ i := by
  constructor
  · omega
  · rw [← pow_add, Nat.add_sub_cancel' hji]

end CdeaGapThresholds
end CollatzConjecture
