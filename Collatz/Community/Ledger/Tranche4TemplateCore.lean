import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche4TemplateCore

/- Tranche-4 template arithmetic core for
lean-0b2f0060b57c (note n-4be26bf233).
Maintainer steer: s=7 template cover is a
bypassed link; do not formalize more tranche
tables as a link. Claimed under pool-exhaustion
steer; census/sample arithmetic only, steer
disclosed. Exact-verified from the note:
gains 740 + 172 + 396 + 86 + 63 + 24 = 1481; missing
7976 - 1481 = 6495; covered
124416 - 6495 = 117921; remaining
distribution sums to 6495; period bound
2^8 * 3^6 = 186624, divisible by 36.
NOT proved: sequences, validity, gains,
cover, Period 7. Collatz is not proved. -/

theorem gain_sum : 740 + 172 + 396 + 86 + 63 + 24 = 1481 := by norm_num

theorem missing_after :
    7976 - 1481 = 6495 := by norm_num

theorem covered_count :
    124416 - 6495 = 117921 := by norm_num

theorem remaining_dist_sum :
    1694 + 1386 + 1309 + 1212 + 594 + 171 + 129 = 6495 := by norm_num

theorem covered_frac_bounds :
    (1 : ℚ) / 2 < 117921 / 124416 ∧
    (117921 : ℚ) / 124416 < 1 := by
  constructor <;> norm_num

theorem period_value : 2^8 * 3^6 = 186624 := by norm_num

theorem period_mod36 : 186624 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 186624) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche4TemplateCore
