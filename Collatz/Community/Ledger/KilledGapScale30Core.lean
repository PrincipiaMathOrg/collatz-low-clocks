import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-30 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 30, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale30Core

theorem scale_30_split (a b : ℕ) :
    32 * (a + b) = 32 * a + 32 * b ∧
    30 * a + b ≤ 32 * (a + b) + 30 := by
  omega

theorem scale_30_package (a b : ℕ) :
    32 * (a + b) = 32 * a + 32 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_30_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale30Core
