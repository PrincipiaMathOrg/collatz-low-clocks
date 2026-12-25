import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche50TemplateCore

/- Tranche-50 template arithmetic core for
lean-1a47f5f45e1d (note n-8f4271be39): Tranche-50 cover 20251 missing, density 0.9949134858056842, L=5971968.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 5 + 179 = 184;
mod36 distribution sums to 20251; total lifts
3981312 = 2 * 5971968 / 3; covered count
3981312 - 20251 = 3961061, covered fraction
between 99/100 and 1; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_sum : 5 + 179 = 184 := by norm_num

theorem mod36_sum :
    2804 + 4516 + 6348 + 728 + 5108 + 747 = 20251 := by
  norm_num

theorem total_lifts : 2 * 5971968 / 3 = 3981312 := by
  norm_num

theorem covered_count : 3981312 - 20251 = 3961061 := by
  norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 3961061 / 3981312 ∧
    (3961061 : ℚ) / 3981312 < 1 := by
  constructor <;> norm_num

theorem period_mod36 : 5971968 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 5971968) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche50TemplateCore
