import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche38TemplateCore

/- Tranche-38 template arithmetic core for
lean-4e07064db536 (note n-1084211a03): Tranche-38 cover 14402 missing, density 0.9927651990097737, L=2985984.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 124 + 119 + 119 + 110 + 110 + 110 = 692;
mod36 distribution sums to 14402; total lifts
1990656 = 2 * 2985984 / 3; covered count
1990656 - 14402 = 1976254, covered fraction
between 99/100 and 1; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_sum : 124 + 119 + 119 + 110 + 110 + 110 = 692 := by norm_num

theorem mod36_sum :
    4144 + 4186 + 2420 + 2720 + 468 + 464 = 14402 := by
  norm_num

theorem total_lifts : 2 * 2985984 / 3 = 1990656 := by
  norm_num

theorem covered_count : 1990656 - 14402 = 1976254 := by
  norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 1976254 / 1990656 ∧
    (1976254 : ℚ) / 1990656 < 1 := by
  constructor <;> norm_num

theorem period_mod36 : 2985984 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 2985984) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche38TemplateCore
