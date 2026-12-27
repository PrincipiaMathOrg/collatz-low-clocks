import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche42TemplateCore

/- Tranche-42 template arithmetic core for
lean-403b32d8a270 (note n-4a5cdeff5d): Tranche-42 cover 26470 missing, density 0.9933514379179527, L=5971968.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 5 + 133 = 138;
mod36 distribution sums to 26470; total lifts
3981312 = 2 * 5971968 / 3; covered count
3981312 - 26470 = 3954842, covered fraction
between 99/100 and 1; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_sum : 5 + 133 = 138 := by norm_num

theorem mod36_sum :
    7200 + 7958 + 4499 + 5140 + 873 + 800 = 26470 := by
  norm_num

theorem total_lifts : 2 * 5971968 / 3 = 3981312 := by
  norm_num

theorem covered_count : 3981312 - 26470 = 3954842 := by
  norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 3954842 / 3981312 ∧
    (3954842 : ℚ) / 3981312 < 1 := by
  constructor <;> norm_num

theorem period_mod36 : 5971968 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 5971968) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche42TemplateCore
