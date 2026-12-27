import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-44 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 44, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale44Core

theorem scale_44_split (a b : ℕ) :
    46 * (a + b) = 46 * a + 46 * b ∧
    44 * a + b ≤ 46 * (a + b) + 44 := by
  omega

theorem scale_44_package (a b : ℕ) :
    46 * (a + b) = 46 * a + 46 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_44_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale44Core
