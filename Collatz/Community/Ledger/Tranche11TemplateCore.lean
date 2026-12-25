import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche11TemplateCore

/- Tranche-11 template arithmetic core for
lean-b879ed177dbb (note n-73db430547).
Maintainer steer: s=7 template cover is a
bypassed link; do not formalize more tranche
tables as a link. Claimed under pool-exhaustion
steer; census/sample arithmetic only, steer
disclosed. Exact-verified from the note:
gains 151 + 148 + 148 + 148 + 139 + 136 = 870; missing
8881 - 870 = 8011; covered
497664 - 8011 = 489653; remaining
distribution sums to 8011; period bound
2^10 * 3^6 = 746496, divisible by 36.
NOT proved: sequences, validity, gains,
cover, Period 7. Collatz is not proved. -/

theorem gain_sum : 151 + 148 + 148 + 148 + 139 + 136 = 870 := by norm_num

theorem missing_after :
    8881 - 870 = 8011 := by norm_num

theorem covered_count :
    497664 - 8011 = 489653 := by norm_num

theorem remaining_dist_sum :
    1952 + 1732 + 1600 + 1140 + 1080 + 351 + 156 = 8011 := by norm_num

theorem covered_frac_bounds :
    (1 : ℚ) / 2 < 489653 / 497664 ∧
    (489653 : ℚ) / 497664 < 1 := by
  constructor <;> norm_num

theorem period_value : 2^10 * 3^6 = 746496 := by norm_num

theorem period_mod36 : 746496 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 746496) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche11TemplateCore
