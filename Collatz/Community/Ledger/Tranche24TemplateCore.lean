import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche24TemplateCore

/- Tranche-24 template arithmetic core for
lean-b210151b4936 (note n-497512ef0c): three R6
templates pe[9,1] gain 18 class 11, pe[2,4] gain
400 class 2, pe[6,3] gain 54 class 34; affine
y -> 1+729y, periods dividing L = 746496.
Exact-verified: 2^9*3=1536, 2^2*3^4=324,
2^6*3^3=1728, all divide 746496; total gain
18+400+54=472.
Proved: those identities, affine fixed-point-free
for y >= 0.
NOT proved here: template sequences, validity
domains, exact gains/classes. Collatz not proved. -/

theorem period₁ : 2 ^ 9 * 3 ^ 1 = 1536 := by norm_num

theorem period₂ : 2 ^ 2 * 3 ^ 4 = 324 := by norm_num

theorem period₃ : 2 ^ 6 * 3 ^ 3 = 1728 := by norm_num

theorem dvd_all : 1536 ∣ 746496 ∧ 324 ∣ 746496 ∧ 1728 ∣ 746496 := by
  norm_num

theorem gain_total : 18 + 400 + 54 = 472 := by norm_num

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche24TemplateCore
