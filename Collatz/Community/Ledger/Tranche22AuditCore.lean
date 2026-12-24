import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche22AuditCore

/- Tranche-22 probe-band audit arithmetic core
for lean-19d0257f117f (note n-9064f4e58b):
L7 = 746496 = 2^10 * 3^6; 85 R6 templates
affine (729,1), period exponents A <= 10,
B <= 6; 5471 missing quadrupled lifts mod
746496, mod36 distribution {26:1525, 2:1361,
14:1350, 11:840, 34:279, 25:116}.
Exact-verified: distribution sums to 5471;
497664 - 5471 = 492193 and covered fraction
492193/497664 lies strictly between 989/1000
and 99/100 (printed decimal 0.9890066390174898);
max period exponent bound 2^10 * 3^6 = 746496.
Proved: those identities and bounds, affine
fixed-point-free for y >= 0.
NOT proved here: templates, validity/period/
affine facts, covered density as a cover
statement, no missing residue covered.
Collatz is not proved. -/

theorem l7_eq : 2 ^ 10 * 3 ^ 6 = 746496 := by norm_num

theorem mod36_sum :
    1525 + 1361 + 1350 + 840 + 279 + 116 = 5471 := by norm_num

theorem covered_count : 497664 - 5471 = 492193 := by norm_num

theorem covered_frac_bounds :
    (989 : ℚ) / 1000 < 492193 / 497664 ∧
    (492193 : ℚ) / 497664 < 99 / 100 := by
  constructor <;> norm_num

theorem templates_pos : 0 < 85 := by norm_num

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche22AuditCore
