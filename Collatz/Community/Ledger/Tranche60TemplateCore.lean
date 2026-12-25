import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche60TemplateCore

/- Tranche-60 template arithmetic core for
lean-42c776a976e6 (note n-102427b80e): Tranche-60 cover 17474 missing, density 0.9956109945666152, L=5971968.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 0 + 203 = 203;
mod36 distribution sums to 17474; total lifts
3981312 = 2 * 5971968 / 3; covered count
3981312 - 17474 = 3963838, covered fraction
between 99/100 and 1; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_sum : 0 + 203 = 203 := by norm_num

theorem mod36_sum :
    2524 + 3340 + 5612 + 728 + 4568 + 702 = 17474 := by
  norm_num

theorem total_lifts : 2 * 5971968 / 3 = 3981312 := by
  norm_num

theorem covered_count : 3981312 - 17474 = 3963838 := by
  norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 3963838 / 3981312 ∧
    (3963838 : ℚ) / 3981312 < 1 := by
  constructor <;> norm_num

theorem period_mod36 : 5971968 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 5971968) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche60TemplateCore
