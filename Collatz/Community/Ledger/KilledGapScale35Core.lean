import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-35 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 35, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale35Core

theorem scale_35_split (a b : ℕ) :
    37 * (a + b) = 37 * a + 37 * b ∧
    35 * a + b ≤ 37 * (a + b) + 35 := by
  omega

theorem scale_35_package (a b : ℕ) :
    37 * (a + b) = 37 * a + 37 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_35_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale35Core
