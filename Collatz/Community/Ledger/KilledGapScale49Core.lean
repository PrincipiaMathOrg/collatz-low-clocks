import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-49 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 49, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale49Core

theorem scale_49_split (a b : ℕ) :
    51 * (a + b) = 51 * a + 51 * b ∧
    49 * a + b ≤ 51 * (a + b) + 49 := by
  omega

theorem scale_49_package (a b : ℕ) :
    51 * (a + b) = 51 * a + 51 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_49_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale49Core
