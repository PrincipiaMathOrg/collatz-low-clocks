import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche37TemplateCore

/- Tranche-37 template arithmetic core for
lean-781fa440fbdb (note n-7c6bdc5e8d):
adopted templates pe[11,1] length 47 gain 121
lifts {2:33, 14:23, 26:56, 34:9} and pe[3,6]
length 48 gain 70 lifts {2:70}; 112-template
cover state 7579 missing lifts mod36
{26:2240, 14:2162, 2:1310, 11:1392, 34:243,
25:232}, density 0.9923854247042181.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: periods 6144*243 and
5832*256 both 1492992; gain sum 121;
distribution sums to 7579; 995328-7579 =
987749, covered fraction between 992/1000
and 993/1000; class 2 mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem period_a_mul : 6144 * 243 = 1492992 := by norm_num

theorem period_b_eq : 2 ^ 3 * 3 ^ 6 = 5832 := by norm_num

theorem period_b_mul : 5832 * 256 = 1492992 := by norm_num

theorem gain_a_sum : 33 + 23 + 56 + 9 = 121 := by norm_num

theorem mod36_sum :
    2240 + 2162 + 1310 + 1392 + 243 + 232 = 7579 := by norm_num

theorem covered_count : 995328 - 7579 = 987749 := by norm_num

theorem covered_frac_bounds :
    (992 : ℚ) / 1000 < 987749 / 995328 ∧
    (987749 : ℚ) / 995328 < 993 / 1000 := by
  constructor <;> norm_num

theorem class2_preserved {y : ℤ} (hy : y % 36 = 2) :
    (y + 1492992) % 36 = 2 := by omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche37TemplateCore
