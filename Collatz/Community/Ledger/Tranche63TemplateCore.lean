import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche63TemplateCore

/- Tranche-63 template arithmetic core for
lean-d7abe0a28481 (note n-f670a096cb): Tranche-63 cover 16960 missing, density 0.9957400977366255, L=5971968.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 2 + 207 = 209;
mod36 distribution sums to 16960; total lifts
3981312 = 2 * 5971968 / 3; covered count
3981312 - 16960 = 3964352, covered fraction
between 99/100 and 1; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_sum : 2 + 207 = 209 := by norm_num

theorem mod36_sum :
    2437 + 3300 + 5405 + 728 + 4406 + 684 = 16960 := by
  norm_num

theorem total_lifts : 2 * 5971968 / 3 = 3981312 := by
  norm_num

theorem covered_count : 3981312 - 16960 = 3964352 := by
  norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 3964352 / 3981312 ∧
    (3964352 : ℚ) / 3981312 < 1 := by
  constructor <;> norm_num

theorem period_mod36 : 5971968 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 5971968) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche63TemplateCore
