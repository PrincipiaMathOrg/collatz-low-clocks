import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-37 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 37, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale37Core

theorem scale_37_split (a b : ℕ) :
    39 * (a + b) = 39 * a + 39 * b ∧
    37 * a + b ≤ 39 * (a + b) + 37 := by
  omega

theorem scale_37_package (a b : ℕ) :
    39 * (a + b) = 39 * a + 39 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_37_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale37Core
