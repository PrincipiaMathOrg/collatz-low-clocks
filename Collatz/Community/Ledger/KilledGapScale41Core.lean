import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-41 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 41, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale41Core

theorem scale_41_split (a b : ℕ) :
    43 * (a + b) = 43 * a + 43 * b ∧
    41 * a + b ≤ 43 * (a + b) + 41 := by
  omega

theorem scale_41_package (a b : ℕ) :
    43 * (a + b) = 43 * a + 43 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_41_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale41Core
