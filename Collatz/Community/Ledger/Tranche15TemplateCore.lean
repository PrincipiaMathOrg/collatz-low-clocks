import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche15TemplateCore

/- Tranche-15 template arithmetic core for
lean-112e8b0554c5 (note n-27f857d96c).
Maintainer steer: s=7 template cover is a
bypassed link; do not formalize more tranche
tables as a link. Claimed under pool-exhaustion
steer; census/sample arithmetic only, steer
disclosed. Exact-verified from the note:
gains 148 + 68 = 216; missing
7029 - 216 = 6813; covered
497664 - 6813 = 490851; remaining
distribution sums to 6813; period bound
2^10 * 3^6 = 746496, divisible by 36.
NOT proved: sequences, validity, gains,
cover, Period 7. Collatz is not proved. -/

theorem gain_sum : 148 + 68 = 216 := by norm_num

theorem missing_after :
    7029 - 216 = 6813 := by norm_num

theorem covered_count :
    497664 - 6813 = 490851 := by norm_num

theorem remaining_dist_sum :
    1647 + 1467 + 1425 + 876 + 963 + 306 + 129 = 6813 := by norm_num

theorem covered_frac_bounds :
    (1 : ℚ) / 2 < 490851 / 497664 ∧
    (490851 : ℚ) / 497664 < 1 := by
  constructor <;> norm_num

theorem period_value : 2^10 * 3^6 = 746496 := by norm_num

theorem period_mod36 : 746496 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 746496) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche15TemplateCore
