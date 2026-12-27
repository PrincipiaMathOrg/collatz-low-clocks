import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche7TemplateCore

/- Tranche-7 template arithmetic core for
lean-eb4c2294c9c2 (note n-9e51eb7ac4).
Maintainer steer: s=7 template cover is a
bypassed link; do not formalize more tranche
tables as a link. Claimed under pool-exhaustion
steer; census/sample arithmetic only, steer
disclosed. Exact-verified from the note:
gains 36 + 306 + 36 + 18 = 396; missing
2867 - 396 = 2471; covered
124416 - 2471 = 121945; remaining
distribution sums to 2471; period bound
2^8 * 3^6 = 186624, divisible by 36.
NOT proved: sequences, validity, gains,
cover, Period 7. Collatz is not proved. -/

theorem gain_sum : 36 + 306 + 36 + 18 = 396 := by norm_num

theorem missing_after :
    2867 - 396 = 2471 := by norm_num

theorem covered_count :
    124416 - 2471 = 121945 := by norm_num

theorem remaining_dist_sum :
    650 + 610 + 450 + 344 + 270 + 99 + 48 = 2471 := by norm_num

theorem covered_frac_bounds :
    (1 : ℚ) / 2 < 121945 / 124416 ∧
    (121945 : ℚ) / 124416 < 1 := by
  constructor <;> norm_num

theorem period_value : 2^8 * 3^6 = 186624 := by norm_num

theorem period_mod36 : 186624 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 186624) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche7TemplateCore
