import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-28 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 28, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale28Core

theorem scale_28_split (a b : ℕ) :
    30 * (a + b) = 30 * a + 30 * b ∧
    28 * a + b ≤ 30 * (a + b) + 28 := by
  omega

theorem scale_28_package (a b : ℕ) :
    30 * (a + b) = 30 * a + 30 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_28_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale28Core
