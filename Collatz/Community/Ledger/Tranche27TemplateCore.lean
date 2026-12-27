import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche27TemplateCore

/- Tranche-27 template arithmetic core for
lean-546a062390f6 (note n-652792cf47): three
pe[11,1] R6 templates, residue condition mod
1492992, affine y -> 1+729y.
Exact-verified: 2^11*3 = 6144, 1492992 = 2*746496,
6144 divides 1492992 (quotient 243).
Proved: those identities, affine fixed-point-free
for y >= 0.
NOT proved here: template sequences, validity
residues. Collatz is not proved. -/

theorem period_eq : 2 ^ 11 * 3 ^ 1 = 6144 := by norm_num

theorem modulus_eq : 1492992 = 2 * 746496 := by norm_num

theorem period_dvd : 6144 ∣ 1492992 := by norm_num

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche27TemplateCore
