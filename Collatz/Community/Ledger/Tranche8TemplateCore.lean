import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche8TemplateCore

/- Tranche-8 template arithmetic core for
lean-0efb9bdfa9e0 (note n-4cf6de3d50).
Maintainer steer: s=7 template cover is a
bypassed link; do not formalize more tranche
tables as a link. Claimed under pool-exhaustion
steer; census/sample arithmetic only, steer
disclosed. Exact-verified from the note:
gains 108 = 108; missing
2471 - 108 = 2363; covered
124416 - 2363 = 122053; remaining
distribution sums to 2363; period bound
2^8 * 3^6 = 186624, divisible by 36.
NOT proved: sequences, validity, gains,
cover, Period 7. Collatz is not proved. -/

theorem gain_sum : 108 = 108 := by norm_num

theorem missing_after :
    2471 - 108 = 2363 := by norm_num

theorem covered_count :
    124416 - 2363 = 122053 := by norm_num

theorem remaining_dist_sum :
    610 + 542 + 450 + 344 + 270 + 99 + 48 = 2363 := by norm_num

theorem covered_frac_bounds :
    (1 : ℚ) / 2 < 122053 / 124416 ∧
    (122053 : ℚ) / 124416 < 1 := by
  constructor <;> norm_num

theorem period_value : 2^8 * 3^6 = 186624 := by norm_num

theorem period_mod36 : 186624 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 186624) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche8TemplateCore
