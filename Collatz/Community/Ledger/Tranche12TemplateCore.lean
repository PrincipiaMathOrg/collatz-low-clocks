import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche12TemplateCore

/- Tranche-12 template arithmetic core for
lean-682e2782e828 (note n-6f28587cad).
Maintainer steer: s=7 template cover is a
bypassed link; do not formalize more tranche
tables as a link. Claimed under pool-exhaustion
steer; census/sample arithmetic only, steer
disclosed. Exact-verified from the note:
gains 148 + 148 + 148 + 148 + 136 = 728; missing
8011 - 728 = 7283; covered
497664 - 7283 = 490381; remaining
distribution sums to 7283; period bound
2^10 * 3^6 = 746496, divisible by 36.
NOT proved: sequences, validity, gains,
cover, Period 7. Collatz is not proved. -/

theorem gain_sum : 148 + 148 + 148 + 148 + 136 = 728 := by norm_num

theorem missing_after :
    8011 - 728 = 7283 := by norm_num

theorem covered_count :
    497664 - 7283 = 490381 := by norm_num

theorem remaining_dist_sum :
    1708 + 1520 + 1500 + 1080 + 1022 + 315 + 138 = 7283 := by norm_num

theorem covered_frac_bounds :
    (1 : ℚ) / 2 < 490381 / 497664 ∧
    (490381 : ℚ) / 497664 < 1 := by
  constructor <;> norm_num

theorem period_value : 2^10 * 3^6 = 746496 := by norm_num

theorem period_mod36 : 746496 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 746496) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche12TemplateCore
