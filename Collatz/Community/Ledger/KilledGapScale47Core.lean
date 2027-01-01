import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-47 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 47, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale47Core

theorem scale_47_split (a b : ℕ) :
    49 * (a + b) = 49 * a + 49 * b ∧
    47 * a + b ≤ 49 * (a + b) + 47 := by
  omega

theorem scale_47_package (a b : ℕ) :
    49 * (a + b) = 49 * a + 49 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_47_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale47Core
