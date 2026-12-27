import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-40 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 40, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale40Core

theorem scale_40_split (a b : ℕ) :
    42 * (a + b) = 42 * a + 42 * b ∧
    40 * a + b ≤ 42 * (a + b) + 40 := by
  omega

theorem scale_40_package (a b : ℕ) :
    42 * (a + b) = 42 * a + 42 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_40_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale40Core
