import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche56TemplateCore

/- Tranche-56 template arithmetic core for
lean-29830f8da717 (note n-b7bcb0ff6f):
1 adopted R6 template pe[10,2],
y -> 1 + 729 * y; 200-template cover state
18784 missing lifts mod L = 5971968, mod36
{2:2649, 11:4276, 14:5681, 25:728, 26:4730,
34:720}, density 0.9952819573045267.
Critic steer (12-16): parked; tranche covers
raise density toward 1 and cannot reach it,
not on a chain to an open step. Census
arithmetic only.
Exact-verified: 2^10 * 3^2 = 9216 and
9216 * 648 = 5971968; distribution sums to
18784; 3981312 - 18784 = 3962528 and covered
fraction 3962528/3981312 lies strictly
between 995/1000 and 996/1000.
NOT proved: template, validity, cover state.
Collatz is not proved. -/

theorem period_eq : 2 ^ 10 * 3 ^ 2 = 9216 := by norm_num

theorem period_mul : 9216 * 648 = 5971968 := by norm_num

theorem mod36_sum :
    2649 + 4276 + 5681 + 728 + 4730 + 720 = 18784 := by norm_num

theorem covered_count : 3981312 - 18784 = 3962528 := by norm_num

theorem covered_frac_bounds :
    (995 : ℚ) / 1000 < 3962528 / 3981312 ∧
    (3962528 : ℚ) / 3981312 < 996 / 1000 := by
  constructor <;> norm_num

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche56TemplateCore
