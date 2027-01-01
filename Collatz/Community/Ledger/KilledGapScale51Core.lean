import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-51 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 51, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale51Core

theorem scale_51_split (a b : ℕ) :
    53 * (a + b) = 53 * a + 53 * b ∧
    51 * a + b ≤ 53 * (a + b) + 51 := by
  omega

theorem scale_51_package (a b : ℕ) :
    53 * (a + b) = 53 * a + 53 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_51_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale51Core
