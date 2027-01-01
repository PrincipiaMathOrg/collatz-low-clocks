import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche36TemplateCore

/- Tranche-36 template arithmetic core for
lean-b36c642cd869 (note n-82b54f03be):
adopted templates pe[11,1] length 45 gain 114
lifts {2:35, 14:23, 26:56} and pe[1,6]
length 48 gain 82 lifts {2:82}; 110-template
cover state 7770 missing lifts mod36
{26:2296, 14:2185, 2:1413, 11:1392, 34:252,
25:232}, density 0.9921935281635802.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: periods 6144*243 and
1458*1024 both 1492992; gain sum 114;
distribution sums to 7770; 995328-7770 =
987558, covered fraction between 992/1000
and 993/1000; class 2 mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem period_a_mul : 6144 * 243 = 1492992 := by norm_num

theorem period_b_mul : 1458 * 1024 = 1492992 := by norm_num

theorem gain_a_sum : 35 + 23 + 56 = 114 := by norm_num

theorem mod36_sum :
    2296 + 2185 + 1413 + 1392 + 252 + 232 = 7770 := by norm_num

theorem covered_count : 995328 - 7770 = 987558 := by norm_num

theorem covered_frac_bounds :
    (992 : ℚ) / 1000 < 987558 / 995328 ∧
    (987558 : ℚ) / 995328 < 993 / 1000 := by
  constructor <;> norm_num

theorem class2_preserved {y : ℤ} (hy : y % 36 = 2) :
    (y + 1492992) % 36 = 2 := by omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche36TemplateCore
