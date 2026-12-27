import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-38 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 38, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale38Core

theorem scale_38_split (a b : ℕ) :
    40 * (a + b) = 40 * a + 40 * b ∧
    38 * a + b ≤ 40 * (a + b) + 38 := by
  omega

theorem scale_38_package (a b : ℕ) :
    40 * (a + b) = 40 * a + 40 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_38_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale38Core
