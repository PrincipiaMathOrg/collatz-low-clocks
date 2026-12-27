import Collatz.Community.Ledger.CatalogueVarianceCore

namespace EntropyCapBeta

/-- Abstract core for the entropy-cap beta word-schema ball count:
the stated rate `beta* = 2.8395137305` as an exact rational lies
strictly between `283/100` and `285/100`, hence below the trivial
`3^P` growth base; the even-letter proportion cap
`0.58496 = 58496/100000 = 3656/6250` lies between `58/100` and
`59/100`; and a conditional ball-count package: a schema count
bounded by `poly * beta^P` with `beta ≤ 285/100` is bounded by
`poly * (285/100)^P` for nonnegative `poly`. The schema/ball
identification, the entropy formula for beta*, and any StepOnS
sparse-cover buyer remain unproved; per the critic steer this
rate statement gives Q at no single caller. -/
theorem beta_bounds :
    (283 : ℚ) / 100 < 28395137305 / 10000000000 ∧
    (28395137305 : ℚ) / 10000000000 < 285 / 100 ∧
    (28395137305 : ℚ) / 10000000000 < 3 := by
  norm_num

theorem proportion_bounds :
    (58 : ℚ) / 100 < 58496 / 100000 ∧
    (58496 : ℚ) / 100000 < 59 / 100 ∧
    (58496 : ℚ) / 100000 = 3656 / 6250 := by
  norm_num

theorem ball_count_package
    {N poly beta : ℚ} {P : ℕ}
    (hpoly : 0 ≤ poly) (hbeta : 0 ≤ beta)
    (hcap : beta ≤ 285 / 100)
    (hN : N ≤ poly * beta ^ P) :
    N ≤ poly * (285 / 100) ^ P := by
  apply le_trans hN
  apply mul_le_mul_of_nonneg_left _ hpoly
  exact pow_le_pow_left₀ hbeta hcap P

theorem package
    {N poly : ℚ} {P : ℕ}
    (hpoly : 0 ≤ poly)
    (hN : N ≤ poly * (28395137305 / 10000000000) ^ P) :
    N ≤ poly * (285 / 100) ^ P ∧
    (28395137305 : ℚ) / 10000000000 < 3 :=
  ⟨ball_count_package hpoly (by norm_num) (by norm_num) hN,
   by norm_num⟩

end EntropyCapBeta
