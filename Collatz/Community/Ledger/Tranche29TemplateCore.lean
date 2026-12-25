import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche29TemplateCore

/- Tranche-29 template arithmetic core for
lean-2891bbba03b8 (note n-6d0f670674):
2 new R6 templates pe[11,1] gain 118
{26:58, 2:37, 14:23} and pe[5,6] gain 112
class 11, period dividing L = 1492992,
affine y -> 1 + 729 * y.
Maintainer steer (2026-12-16): s=7 cover
bypassed; tranche templates are census
rows, not a link. Census arithmetic only.
Exact-verified: 2^11 * 3 = 6144,
6144 * 243 = 1492992; 2^5 * 3^6 = 23328,
23328 * 64 = 1492992; 58 + 37 + 23 = 118;
118 + 112 = 230; class 11 mod 36 preserved
under y -> y + 1492992.
NOT proved: sequences, validity, gains.
Collatz is not proved. -/

theorem period_a_eq : 2 ^ 11 * 3 ^ 1 = 6144 := by norm_num

theorem period_a_mul : 6144 * 243 = 1492992 := by norm_num

theorem period_b_eq : 2 ^ 5 * 3 ^ 6 = 23328 := by norm_num

theorem period_b_mul : 23328 * 64 = 1492992 := by norm_num

theorem gain_a_sum : 58 + 37 + 23 = 118 := by norm_num

theorem gain_total : 118 + 112 = 230 := by norm_num

theorem class11_preserved {y : ℤ} (hy : y % 36 = 11) :
    (y + 1492992) % 36 = 11 := by omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche29TemplateCore
