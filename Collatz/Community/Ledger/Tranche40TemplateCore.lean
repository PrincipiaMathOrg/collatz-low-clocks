import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche40TemplateCore

/- Tranche-40 template arithmetic core for
lean-db346c799668 (note n-799e94659d): Tranche-40 cover 13874 missing, density 0.9930304382073045, L=2985984.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 31 + 23 + 56 = 110;
mod36 distribution sums to 13874; total lifts
1990656 = 2 * 2985984 / 3; covered count
1990656 - 13874 = 1976782, covered fraction
between 99/100 and 1; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_sum : 31 + 23 + 56 = 110 := by norm_num

theorem mod36_sum :
    3824 + 4140 + 2358 + 2684 + 468 + 400 = 13874 := by
  norm_num

theorem total_lifts : 2 * 2985984 / 3 = 1990656 := by
  norm_num

theorem covered_count : 1990656 - 13874 = 1976782 := by
  norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 1976782 / 1990656 ∧
    (1976782 : ℚ) / 1990656 < 1 := by
  constructor <;> norm_num

theorem period_mod36 : 2985984 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 2985984) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche40TemplateCore
