import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche54TemplateCore

/- Tranche-54 template arithmetic core for
lean-7fb3c00c5cf6 (note n-0f15fdf9c1): Tranche-54 cover 18994 missing, density 0.9952292108731996, L=5971968.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 5 + 192 = 197;
mod36 distribution sums to 18994; total lifts
3981312 = 2 * 5971968 / 3; covered count
3981312 - 18994 = 3962318, covered fraction
between 99/100 and 1; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_sum : 5 + 192 = 197 := by norm_num

theorem mod36_sum :
    2690 + 4368 + 5704 + 728 + 4784 + 720 = 18994 := by
  norm_num

theorem total_lifts : 2 * 5971968 / 3 = 3981312 := by
  norm_num

theorem covered_count : 3981312 - 18994 = 3962318 := by
  norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 3962318 / 3981312 ∧
    (3962318 : ℚ) / 3981312 < 1 := by
  constructor <;> norm_num

theorem period_mod36 : 5971968 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 5971968) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche54TemplateCore
