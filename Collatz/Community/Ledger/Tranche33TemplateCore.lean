import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche33TemplateCore

/- Tranche-33 template arithmetic core for
lean-1d57b94bfc40 (note n-06e7536734):
adopted R6 template pe[1,6], length 48,
y -> 1 + 729 * y, gain 86 missing lifts all
class 2 mod 36; 105-template cover state
8239 missing lifts, mod36 distribution
{26:2494, 14:2277, 2:1565, 11:1392, 34:279,
25:232}, density 0.991722326710391.
Maintainer steer on the part (2026-12-16):
s=7 template cover is bypassed by
PeriodAffineBypass.period_iff; tranche
templates are census rows, not a link.
This file is census arithmetic only.
Exact-verified: 2 * 3^6 = 1458 and
1458 * 1024 = 1492992; distribution sums to
8239; 995328 - 8239 = 987089 and covered
fraction 987089/995328 lies strictly between
991/1000 and 992/1000; class 2 mod 36
preserved under y -> y + 1492992.
NOT proved here: sequence, validity classes,
gain 86, cover state/density as a cover
statement. Collatz is not proved. -/

theorem period_eq : 2 ^ 1 * 3 ^ 6 = 1458 := by norm_num

theorem period_mul : 1458 * 1024 = 1492992 := by norm_num

theorem mod36_sum :
    2494 + 2277 + 1565 + 1392 + 279 + 232 = 8239 := by norm_num

theorem covered_count : 995328 - 8239 = 987089 := by norm_num

theorem covered_frac_bounds :
    (991 : ℚ) / 1000 < 987089 / 995328 ∧
    (987089 : ℚ) / 995328 < 992 / 1000 := by
  constructor <;> norm_num

theorem class2_preserved {y : ℤ} (hy : y % 36 = 2) :
    (y + 1492992) % 36 = 2 := by omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche33TemplateCore
