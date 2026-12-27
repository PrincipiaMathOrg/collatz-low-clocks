import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche34TemplateCore

/- Tranche-34 template arithmetic core for
lean-3b201aafa113 (note n-461ac9f802):
two adopted templates pe[10,1] length 41
gain 64 lifts {14:46, 34:18} and pe[11,1]
length 43 gain 125 lifts {2:35, 14:23,
26:58, 34:9}; 107-template cover state
8050 missing lifts mod36 {26:2436, 14:2208,
2:1530, 11:1392, 34:252, 25:232}, density
0.9919122138631687. Maintainer steer:
s=7 cover bypassed, census rows not a link.
Exact-verified: periods 3072*486 and
6144*243 both 1492992; gain sums 64 and
125; distribution sums to 8050;
995328 - 8050 = 987278, covered fraction
between 991/1000 and 992/1000.
NOT proved: sequences, validity, gains,
cover state. Collatz is not proved. -/

theorem period_a_mul : 3072 * 486 = 1492992 := by norm_num

theorem period_b_mul : 6144 * 243 = 1492992 := by norm_num

theorem gain_a_sum : 46 + 18 = 64 := by norm_num

theorem gain_b_sum : 35 + 23 + 58 + 9 = 125 := by norm_num

theorem mod36_sum :
    2436 + 2208 + 1530 + 1392 + 252 + 232 = 8050 := by norm_num

theorem covered_count : 995328 - 8050 = 987278 := by norm_num

theorem covered_frac_bounds :
    (991 : ℚ) / 1000 < 987278 / 995328 ∧
    (987278 : ℚ) / 995328 < 992 / 1000 := by
  constructor <;> norm_num

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche34TemplateCore
