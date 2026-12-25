import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche2TemplateCore

/- Tranche-2 template arithmetic core for
lean-a32dde27a08a (note n-cf310946eb).
Maintainer steer: s=7 template cover is a
bypassed link; do not formalize more tranche
tables as a link. Claimed under pool-exhaustion
steer; census/sample arithmetic only, steer
disclosed. Exact-verified from the note:
gains 1214 + 918 + 767 + 519 + 474 + 353 + 262 + 448 + 405 + 189 + 165 + 136 + 89 = 5939; missing
13713 - 5939 = 7774; covered
30000 - 7774 = 22226; remaining
distribution sums to 7774; period bound
2^8 * 3^4 = 20736, divisible by 36.
NOT proved: sequences, validity, gains,
cover, Period 7. Collatz is not proved. -/

theorem gain_sum : 1214 + 918 + 767 + 519 + 474 + 353 + 262 + 448 + 405 + 189 + 165 + 136 + 89 = 5939 := by norm_num

theorem missing_after :
    13713 - 5939 = 7774 := by norm_num

theorem covered_count :
    30000 - 7774 = 22226 := by norm_num

theorem remaining_dist_sum :
    1669 + 2328 + 3777 = 7774 := by norm_num

theorem covered_frac_bounds :
    (1 : ℚ) / 2 < 22226 / 30000 ∧
    (22226 : ℚ) / 30000 < 1 := by
  constructor <;> norm_num

theorem period_value : 2^8 * 3^4 = 20736 := by norm_num

theorem period_mod36 : 20736 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 20736) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche2TemplateCore
