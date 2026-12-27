import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche44TemplateCore

/- Tranche-44 template arithmetic core for
lean-62d099cc7117 (note n-d14f6fc371): Tranche-44 cover 24253 missing, density 0.9939082895286779, L=5971968.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 5 + 146 = 151;
mod36 distribution sums to 24253; total lifts
3981312 = 2 * 5971968 / 3; covered count
3981312 - 24253 = 3957059, covered fraction
between 99/100 and 1; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_sum : 5 + 146 = 151 := by norm_num

theorem mod36_sum :
    3627 + 5064 + 7406 + 800 + 6528 + 828 = 24253 := by
  norm_num

theorem total_lifts : 2 * 5971968 / 3 = 3981312 := by
  norm_num

theorem covered_count : 3981312 - 24253 = 3957059 := by
  norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 3957059 / 3981312 ∧
    (3957059 : ℚ) / 3981312 < 1 := by
  constructor <;> norm_num

theorem period_mod36 : 5971968 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 5971968) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche44TemplateCore
