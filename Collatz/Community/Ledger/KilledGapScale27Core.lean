import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-27 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 27, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale27Core

theorem scale_27_split (a b : ℕ) :
    29 * (a + b) = 29 * a + 29 * b ∧
    27 * a + b ≤ 29 * (a + b) + 27 := by
  omega

theorem scale_27_package (a b : ℕ) :
    29 * (a + b) = 29 * a + 29 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_27_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale27Core
