import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche6TemplateCore

/- Tranche-6 template arithmetic core for
lean-0acbe53b4888 (note n-c5fce75c3a).
Maintainer steer: s=7 template cover is a
bypassed link; do not formalize more tranche
tables as a link. Claimed under pool-exhaustion
steer; census/sample arithmetic only, steer
disclosed. Exact-verified from the note:
gains 600 + 306 + 72 + 18 + 72 + 68 + 24 = 1160; missing
4027 - 1160 = 2867; covered
124416 - 2867 = 121549; remaining
distribution sums to 2867; period bound
2^8 * 3^6 = 186624, divisible by 36.
NOT proved: sequences, validity, gains,
cover, Period 7. Collatz is not proved. -/

theorem gain_sum : 600 + 306 + 72 + 18 + 72 + 68 + 24 = 1160 := by norm_num

theorem missing_after :
    4027 - 1160 = 2867 := by norm_num

theorem covered_count :
    124416 - 2867 = 121549 := by norm_num

theorem remaining_dist_sum :
    780 + 732 + 540 + 344 + 270 + 153 + 48 = 2867 := by norm_num

theorem covered_frac_bounds :
    (1 : ℚ) / 2 < 121549 / 124416 ∧
    (121549 : ℚ) / 124416 < 1 := by
  constructor <;> norm_num

theorem period_value : 2^8 * 3^6 = 186624 := by norm_num

theorem period_mod36 : 186624 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 186624) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche6TemplateCore
