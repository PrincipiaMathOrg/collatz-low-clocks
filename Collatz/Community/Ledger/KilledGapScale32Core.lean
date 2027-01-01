import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-32 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 32, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale32Core

theorem scale_32_split (a b : ℕ) :
    34 * (a + b) = 34 * a + 34 * b ∧
    32 * a + b ≤ 34 * (a + b) + 32 := by
  omega

theorem scale_32_package (a b : ℕ) :
    34 * (a + b) = 34 * a + 34 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_32_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale32Core
