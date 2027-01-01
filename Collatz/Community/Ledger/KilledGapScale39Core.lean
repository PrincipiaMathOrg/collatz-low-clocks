import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-39 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 39, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale39Core

theorem scale_39_split (a b : ℕ) :
    41 * (a + b) = 41 * a + 41 * b ∧
    39 * a + b ≤ 41 * (a + b) + 39 := by
  omega

theorem scale_39_package (a b : ℕ) :
    41 * (a + b) = 41 * a + 41 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_39_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale39Core
