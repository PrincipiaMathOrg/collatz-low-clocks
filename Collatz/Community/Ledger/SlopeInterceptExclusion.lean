import Mathlib

namespace CollatzConjecture.SlopeInterceptExclusion

/-- Slope/intercept exclusion core: an affine price
`K x = a * x + b` with slope `a ≥ 1` and intercept `b ≥ 0`
satisfies `K L ≥ L` at every depth `L`. -/
theorem affine_price_ge_depth {a b L : ℚ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hL : 0 ≤ L) : L ≤ a * L + b := by
  nlinarith [mul_le_mul_of_nonneg_right ha hL]

/-- Hence no such price is sublinear at any positive depth:
`K L < L` is impossible, and in particular a retained-helper
price bounded by `L - 1` at depth `L ≤ 25` (or any depth) is
excluded under slope `≥ 1`, intercept `≥ 0`. -/
theorem no_sublinear_affine_price {a b L : ℚ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hL : 0 ≤ L) : ¬ a * L + b < L :=
  not_lt.mpr (affine_price_ge_depth ha hb hL)

/-- Two-point form: slope at least `1` forces price growth at
least the depth gap, regardless of intercept. -/
theorem affine_growth_ge_gap {a b x y : ℚ} (ha : 1 ≤ a) (hxy : x ≤ y) :
    y - x ≤ (a * y + b) - (a * x + b) := by
  nlinarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hxy)]

end CollatzConjecture.SlopeInterceptExclusion
