import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche52TemplateCore

/- Tranche-52 template arithmetic core for
lean-6e6692d11618 (note n-a0a876d229): Tranche-52 cover 19566 missing, density 0.9950855396412037, L=5971968.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 4 + 186 = 190;
mod36 distribution sums to 19566; total lifts
3981312 = 2 * 5971968 / 3; covered count
3981312 - 19566 = 3961746, covered fraction
between 99/100 and 1; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_sum : 4 + 186 = 190 := by norm_num

theorem mod36_sum :
    2712 + 4516 + 5980 + 728 + 4892 + 738 = 19566 := by
  norm_num

theorem total_lifts : 2 * 5971968 / 3 = 3981312 := by
  norm_num

theorem covered_count : 3981312 - 19566 = 3961746 := by
  norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 3961746 / 3981312 ∧
    (3961746 : ℚ) / 3981312 < 1 := by
  constructor <;> norm_num

theorem period_mod36 : 5971968 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 5971968) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche52TemplateCore
