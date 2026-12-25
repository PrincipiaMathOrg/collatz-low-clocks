import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche31TemplateCore

/- Tranche-31 template arithmetic core for
lean-0c19f6106ab9 (note n-8dbb8255af):
2 adopted templates pe[11,1] gain 118 lifts
{26:58, 2:37, 14:23} and pe[9,1] gain 36
class-11 lifts, y -> 1 + 729 * y mod
L = 1492992. Maintainer steer (2026-12-16):
s=7 cover bypassed; census rows, not a link.
Exact-verified: 2^11 * 3 = 6144,
6144 * 243 = 1492992; 2^9 * 3 = 1536,
1536 * 972 = 1492992; 58 + 37 + 23 = 118;
118 + 36 = 154; class 11 mod 36 preserved
under y -> y + 1492992.
NOT proved: sequences, validity, gains.
Collatz is not proved. -/

theorem period_a_eq : 2 ^ 11 * 3 ^ 1 = 6144 := by norm_num

theorem period_a_mul : 6144 * 243 = 1492992 := by norm_num

theorem period_b_eq : 2 ^ 9 * 3 ^ 1 = 1536 := by norm_num

theorem period_b_mul : 1536 * 972 = 1492992 := by norm_num

theorem gain_a_sum : 58 + 37 + 23 = 118 := by norm_num

theorem gain_total : 118 + 36 = 154 := by norm_num

theorem class11_preserved {y : ℤ} (hy : y % 36 = 11) :
    (y + 1492992) % 36 = 11 := by omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche31TemplateCore
