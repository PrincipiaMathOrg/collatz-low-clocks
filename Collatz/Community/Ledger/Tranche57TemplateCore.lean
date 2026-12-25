import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche57TemplateCore

/- Tranche-57 template arithmetic core for
lean-e9962a9c7028 (note n-dd9d5b25c7): Tranche-57 cover 17590 missing, density 0.995581858442644, L=5971968.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 2 + 200 = 202;
mod36 distribution sums to 17590; total lifts
3981312 = 2 * 5971968 / 3; covered count
3981312 - 17590 = 3963722, covered fraction
between 99/100 and 1; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_sum : 2 + 200 = 202 := by norm_num

theorem mod36_sum :
    2563 + 3340 + 5635 + 728 + 4622 + 702 = 17590 := by
  norm_num

theorem total_lifts : 2 * 5971968 / 3 = 3981312 := by
  norm_num

theorem covered_count : 3981312 - 17590 = 3963722 := by
  norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 3963722 / 3981312 ∧
    (3963722 : ℚ) / 3981312 < 1 := by
  constructor <;> norm_num

theorem period_mod36 : 5971968 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 5971968) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche57TemplateCore
