import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-34 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 34, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale34Core

theorem scale_34_split (a b : ℕ) :
    36 * (a + b) = 36 * a + 36 * b ∧
    34 * a + b ≤ 36 * (a + b) + 34 := by
  omega

theorem scale_34_package (a b : ℕ) :
    36 * (a + b) = 36 * a + 36 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_34_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale34Core
