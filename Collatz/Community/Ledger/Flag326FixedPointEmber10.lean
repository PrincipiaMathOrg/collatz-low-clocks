import Mathlib

namespace CollatzConjecture.Flag326FixedPointEmber10

/-- Numerator `num` of the (3,26) flag transition (n-79442a0c8f §1), where
`2e' = num` and `g' = g + b - a`. Regimes in the note's order: `g = 0, g' = -1`;
`g = -1, g' = 0`; `g, g' ≥ 0`; `g, g' < 0`. Powers are written with `toNat`:
in each regime the exponent is nonnegative for bit branches `a, b ∈ {0, 1}`
(and `g' = g + b - a`), so `toNat` is exact there; the final else branch
(`g ≥ 0, g' < 0` with `g ≠ 0`, resp. `g < 0, g' ≥ 0` with `g ≠ -1`) is
unreachable for bits and defaults to the `g, g' ≥ 0` formula. -/
def flagNum (e g a b : ℤ) : ℤ :=
  let g2 := g + b - a
  if g = 0 ∧ g2 = -1 then -3 * e + 1
  else if g = -1 ∧ g2 = 0 then 1 - e
  else if 0 ≤ g ∧ 0 ≤ g2 then (3 : ℤ) ^ b.toNat * e + b - a * (3 : ℤ) ^ g2.toNat
  else if g < 0 ∧ g2 < 0 then (3 : ℤ) ^ a.toNat * e + a - b * (3 : ℤ) ^ (-g2).toNat
  else (3 : ℤ) ^ b.toNat * e + b - a * (3 : ℤ) ^ g2.toNat

/-- The (3,26) flag transition: `(e', g') = (num / 2, g + b - a)`. -/
def flagStep (e g a b : ℤ) : ℤ × ℤ := (flagNum e g a b / 2, g + b - a)

lemma flagStep_snd (e g a b : ℤ) : (flagStep e g a b).2 = g + b - a := rfl

/-- All-ones fixed point: branch `(1, 1)` at `(e, g) = (26, 3)` returns
`(26, 3)`. In the `g, g' ≥ 0` regime: `num = 3^1 · 26 + 1 - 1 · 3^3 = 52`. -/
lemma fixed_point_step : flagStep 26 3 1 1 = (26, 3) := by decide

/-- Zero branch at `(26, 3)`: `num = 3^0 · 26 + 0 - 0 = 26`, so `e' = 13`. -/
lemma zero_branch_e : (flagStep 26 3 0 0).1 = 13 := by decide

end CollatzConjecture.Flag326FixedPointEmber10
