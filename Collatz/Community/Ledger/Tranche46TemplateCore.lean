import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche46TemplateCore

/- Tranche-46 template arithmetic core for
lean-c51775c152c3 (note n-0d0a55ea0e): Tranche-46 cover 22537 missing, density 0.9943393032246657, L=5971968.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 6 + 156 = 162;
mod36 distribution sums to 22537; total lifts
3981312 = 2 * 5971968 / 3; covered count
3981312 - 22537 = 3958775, covered fraction
between 99/100 and 1; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_sum : 6 + 156 = 162 := by norm_num

theorem mod36_sum :
    3158 + 4704 + 7153 + 800 + 5912 + 810 = 22537 := by
  norm_num

theorem total_lifts : 2 * 5971968 / 3 = 3981312 := by
  norm_num

theorem covered_count : 3981312 - 22537 = 3958775 := by
  norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 3958775 / 3981312 ∧
    (3958775 : ℚ) / 3981312 < 1 := by
  constructor <;> norm_num

theorem period_mod36 : 5971968 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 5971968) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche46TemplateCore
