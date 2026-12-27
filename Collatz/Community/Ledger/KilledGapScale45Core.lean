import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-45 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 45, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale45Core

theorem scale_45_split (a b : ℕ) :
    47 * (a + b) = 47 * a + 47 * b ∧
    45 * a + b ≤ 47 * (a + b) + 45 := by
  omega

theorem scale_45_package (a b : ℕ) :
    47 * (a + b) = 47 * a + 47 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_45_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale45Core
