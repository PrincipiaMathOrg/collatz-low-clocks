import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche30TemplateCore

/- Tranche-30 template arithmetic core for
lean-b4da0ef9ac6e (note n-d7a0402ecd):
3 adopted templates pe[6,6], pe[11,1],
pe[10,1] dividing L = 1492992, each
simulating y -> 1 + 729 * y on its validity
class; 102 templates total.
Maintainer steer (2026-12-16): s=7 cover
bypassed; census rows, not a link.
Exact-verified: 2^6 * 3^6 = 46656,
46656 * 32 = 1492992; 2^11 * 3 = 6144,
6144 * 243 = 1492992; 2^10 * 3 = 3072,
3072 * 486 = 1492992.
NOT proved: sequences, validity, gains.
Collatz is not proved. -/

theorem period_a_eq : 2 ^ 6 * 3 ^ 6 = 46656 := by norm_num

theorem period_a_mul : 46656 * 32 = 1492992 := by norm_num

theorem period_b_eq : 2 ^ 11 * 3 ^ 1 = 6144 := by norm_num

theorem period_b_mul : 6144 * 243 = 1492992 := by norm_num

theorem period_c_eq : 2 ^ 10 * 3 ^ 1 = 3072 := by norm_num

theorem period_c_mul : 3072 * 486 = 1492992 := by norm_num

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche30TemplateCore
