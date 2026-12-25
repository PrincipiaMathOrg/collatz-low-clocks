import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche3TemplateCore

/- Tranche-3 template arithmetic core for
lean-4dc010125ac3 (note n-d2c1736ef1).
Maintainer steer: s=7 template cover is a
bypassed link; do not formalize more tranche
tables as a link. Claimed under pool-exhaustion
steer; census/sample arithmetic only, steer
disclosed. Exact-verified from the note:
gains 3476 + 970 + 321 + 88 + 707 + 130 + 34 + 79 + 45 + 22 = 5872; missing
7774 - 5872 = 1902; covered
30000 - 1902 = 28098; remaining
distribution sums to 1902; period bound
2^8 * 3^6 = 186624, divisible by 36.
NOT proved: sequences, validity, gains,
cover, Period 7. Collatz is not proved. -/

theorem gain_sum : 3476 + 970 + 321 + 88 + 707 + 130 + 34 + 79 + 45 + 22 = 5872 := by norm_num

theorem missing_after :
    7774 - 5872 = 1902 := by norm_num

theorem covered_count :
    30000 - 1902 = 28098 := by norm_num

theorem remaining_dist_sum :
    529 + 486 + 337 + 289 + 174 + 48 + 39 = 1902 := by norm_num

theorem covered_frac_bounds :
    (1 : ℚ) / 2 < 28098 / 30000 ∧
    (28098 : ℚ) / 30000 < 1 := by
  constructor <;> norm_num

theorem period_value : 2^8 * 3^6 = 186624 := by norm_num

theorem period_mod36 : 186624 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 186624) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche3TemplateCore
