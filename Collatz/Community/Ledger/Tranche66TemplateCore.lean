import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche66TemplateCore

/- Tranche-66 template arithmetic core for
lean-30eec068a45e (note n-0cbde7a490): Tranche-66 cover 16668 missing, density 0.9958134403935185, L=5971968.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 3 + 210 = 213;
mod36 distribution sums to 16668; total lifts
3981312 = 2 * 5971968 / 3; covered count
3981312 - 16668 = 3964644, covered fraction
between 99/100 and 1; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_sum : 3 + 210 = 213 := by norm_num

theorem mod36_sum :
    2372 + 3204 + 5382 + 728 + 4298 + 684 = 16668 := by
  norm_num

theorem total_lifts : 2 * 5971968 / 3 = 3981312 := by
  norm_num

theorem covered_count : 3981312 - 16668 = 3964644 := by
  norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 3964644 / 3981312 ∧
    (3964644 : ℚ) / 3981312 < 1 := by
  constructor <;> norm_num

theorem period_mod36 : 5971968 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 5971968) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche66TemplateCore
