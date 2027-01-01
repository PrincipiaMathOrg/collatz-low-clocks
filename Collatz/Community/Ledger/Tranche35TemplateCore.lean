import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche35TemplateCore

/- Tranche-35 template arithmetic core for
lean-1276f12ba889 (note n-fbeffdb9f0):
adopted R6 template pe[1,6], length 46,
gain 84 lifts {26:84}, y -> 1 + 729 * y;
108-template cover state 7966 missing lifts,
mod36 {26:2352, 14:2208, 2:1530, 11:1392,
34:252, 25:232}, density 0.9919966081532922.
Maintainer steer (2026-12-16): s=7 template
cover bypassed by PeriodAffineBypass.period_iff;
tranche templates are census rows, not a link.
This file is census arithmetic only.
Exact-verified: 2 * 3^6 = 1458,
1458 * 1024 = 1492992; distribution sums to
7966; 995328 - 7966 = 987362 and covered
fraction 987362/995328 lies strictly between
991/1000 and 992/1000; class 26 mod 36
preserved under y -> y + 1492992.
NOT proved: sequence, validity, gain, cover.
Collatz is not proved. -/

theorem period_eq : 2 ^ 1 * 3 ^ 6 = 1458 := by norm_num

theorem period_mul : 1458 * 1024 = 1492992 := by norm_num

theorem mod36_sum :
    2352 + 2208 + 1530 + 1392 + 252 + 232 = 7966 := by norm_num

theorem covered_count : 995328 - 7966 = 987362 := by norm_num

theorem covered_frac_bounds :
    (991 : ℚ) / 1000 < 987362 / 995328 ∧
    (987362 : ℚ) / 995328 < 992 / 1000 := by
  constructor <;> norm_num

theorem class26_preserved {y : ℤ} (hy : y % 36 = 26) :
    (y + 1492992) % 36 = 26 := by omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche35TemplateCore
