import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche18Round2Core

/- Tranche-18 round-2 template arithmetic core
for lean-5bc2a98fbde2 (note n-400b3163ee): three
R6 templates gains 148/18/18, period exponents
[10,1]/[9,1]/[9,3], affine y -> 1+729y, validity
invariant under y -> y+746496.
Exact-verified: periods 3072, 1536, 13824 all
divide 746496; total gain 184.
Proved: those identities, affine fixed-point-free
for y >= 0.
NOT proved here: template sequences, validity
residues, gains. Collatz is not proved. -/

theorem periods : 2 ^ 10 * 3 ^ 1 = 3072 ∧
    2 ^ 9 * 3 ^ 1 = 1536 ∧ 2 ^ 9 * 3 ^ 3 = 13824 := by norm_num

theorem dvd_all : 3072 ∣ 746496 ∧ 1536 ∣ 746496 ∧
    13824 ∣ 746496 := by norm_num

theorem gain_total : 148 + 18 + 18 = 184 := by norm_num

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche18Round2Core
