import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-46 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 46, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale46Core

theorem scale_46_split (a b : ℕ) :
    48 * (a + b) = 48 * a + 48 * b ∧
    46 * a + b ≤ 48 * (a + b) + 46 := by
  omega

theorem scale_46_package (a b : ℕ) :
    48 * (a + b) = 48 * a + 48 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_46_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale46Core
