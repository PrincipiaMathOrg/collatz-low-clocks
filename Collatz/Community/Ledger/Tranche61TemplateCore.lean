import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche61TemplateCore

/- Tranche-61 template arithmetic core for
lean-c40b8ff65410 (note n-36c716e3f6): Tranche-61 cover 17215 missing, density 0.9956760484985854, L=5971968.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 3 + 203 = 206;
mod36 distribution sums to 17215; total lifts
3981312 = 2 * 5971968 / 3; covered count
3981312 - 17215 = 3964097, covered fraction
between 99/100 and 1; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_sum : 3 + 203 = 206 := by norm_num

theorem mod36_sum :
    2459 + 3300 + 5566 + 728 + 4460 + 702 = 17215 := by
  norm_num

theorem total_lifts : 2 * 5971968 / 3 = 3981312 := by
  norm_num

theorem covered_count : 3981312 - 17215 = 3964097 := by
  norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 3964097 / 3981312 ∧
    (3964097 : ℚ) / 3981312 < 1 := by
  constructor <;> norm_num

theorem period_mod36 : 5971968 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 5971968) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche61TemplateCore
