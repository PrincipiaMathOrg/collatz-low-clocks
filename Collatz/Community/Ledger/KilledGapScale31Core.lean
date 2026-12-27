import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-31 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 31, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale31Core

theorem scale_31_split (a b : ℕ) :
    33 * (a + b) = 33 * a + 33 * b ∧
    31 * a + b ≤ 33 * (a + b) + 31 := by
  omega

theorem scale_31_package (a b : ℕ) :
    33 * (a + b) = 33 * a + 33 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_31_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale31Core
