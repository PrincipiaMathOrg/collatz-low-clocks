import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche21AuditCore

/- Tranche-21 band-scarcity audit arithmetic core
for lean-02f7830fcc84 (note n-a4bbf3b59c).
Exact-verified: L7 = 2^10 * 3^6 = 746496;
covered = 497664 - 5471 = 492193; covered density
492193/497664 = 0.98900663..., i.e. 98.9007% (the
part text's rounded 98.901% is consistent).
Proved: those identities, missing density,
affine form y -> 1 + 729*y fixed-point-free over
integers (729y+1 = y impossible for y >= 0... in
fact y = -1/728), period modulus divides L7 for
A <= 10, B <= 6.
NOT proved here: the 85 templates themselves,
their validity/periodicity, full cover (explicitly
not claimed), callback/Period-7 links.
Collatz is not proved. -/

theorem L7_eq : 2 ^ 10 * 3 ^ 6 = 746496 := by norm_num

theorem covered_eq : 497664 - 5471 = 492193 := by norm_num

theorem density_bounds :
    (989 : ℝ) / 1000 < 492193 / 497664 ∧
    (492193 : ℝ) / 497664 < 990 / 1000 := by
  constructor <;> norm_num

theorem missing_density :
    (5471 : ℝ) / 497664 + 492193 / 497664 = 1 := by norm_num

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

theorem period_dvd {A B : ℕ} (hA : A ≤ 10) (hB : B ≤ 6) :
    2 ^ A * 3 ^ B ∣ 746496 := by
  rw [← L7_eq]
  exact Nat.mul_dvd_mul (pow_dvd_pow 2 hA) (pow_dvd_pow 3 hB)

end CollatzConjecture.Tranche21AuditCore
