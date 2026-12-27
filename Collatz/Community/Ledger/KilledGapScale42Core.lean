import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-42 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 42, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale42Core

theorem scale_42_split (a b : ℕ) :
    44 * (a + b) = 44 * a + 44 * b ∧
    42 * a + b ≤ 44 * (a + b) + 42 := by
  omega

theorem scale_42_package (a b : ℕ) :
    44 * (a + b) = 44 * a + 44 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_42_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale42Core
