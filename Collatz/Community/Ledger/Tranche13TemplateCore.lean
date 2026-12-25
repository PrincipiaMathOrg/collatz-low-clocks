import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche13TemplateCore

/- Tranche-13 template arithmetic core for
lean-4c99e6c146fe (note n-1edaed6654).
Maintainer steer: s=7 template cover is a
bypassed link; do not formalize more tranche
tables as a link. Claimed under pool-exhaustion
steer; census/sample arithmetic only, steer
disclosed. Exact-verified from the note:
gains 64 = 64; missing
7283 - 64 = 7219; covered
497664 - 7219 = 490445; remaining
distribution sums to 7219; period bound
2^10 * 3^6 = 746496, divisible by 36.
NOT proved: sequences, validity, gains,
cover, Period 7. Collatz is not proved. -/

theorem gain_sum : 64 = 64 := by norm_num

theorem missing_after :
    7283 - 64 = 7219 := by norm_num

theorem covered_count :
    497664 - 7219 = 490445 := by norm_num

theorem remaining_dist_sum :
    1708 + 1520 + 1500 + 1016 + 1022 + 315 + 138 = 7219 := by norm_num

theorem covered_frac_bounds :
    (1 : ℚ) / 2 < 490445 / 497664 ∧
    (490445 : ℚ) / 497664 < 1 := by
  constructor <;> norm_num

theorem period_value : 2^10 * 3^6 = 746496 := by norm_num

theorem period_mod36 : 746496 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 746496) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche13TemplateCore
