import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-36 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 36, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale36Core

theorem scale_36_split (a b : ℕ) :
    38 * (a + b) = 38 * a + 38 * b ∧
    36 * a + b ≤ 38 * (a + b) + 36 := by
  omega

theorem scale_36_package (a b : ℕ) :
    38 * (a + b) = 38 * a + 38 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_36_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale36Core
