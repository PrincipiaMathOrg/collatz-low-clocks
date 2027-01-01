import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-33 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 33, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale33Core

theorem scale_33_split (a b : ℕ) :
    35 * (a + b) = 35 * a + 35 * b ∧
    33 * a + b ≤ 35 * (a + b) + 33 := by
  omega

theorem scale_33_package (a b : ℕ) :
    35 * (a + b) = 35 * a + 35 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_33_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale33Core
