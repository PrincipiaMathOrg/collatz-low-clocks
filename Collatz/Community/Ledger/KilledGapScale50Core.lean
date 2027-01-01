import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-50 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 50, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale50Core

theorem scale_50_split (a b : ℕ) :
    52 * (a + b) = 52 * a + 52 * b ∧
    50 * a + b ≤ 52 * (a + b) + 50 := by
  omega

theorem scale_50_package (a b : ℕ) :
    52 * (a + b) = 52 * a + 52 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_50_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale50Core
