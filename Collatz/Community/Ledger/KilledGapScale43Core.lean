import Collatz.Community.Ledger.KilledGapExponentCore

/- Killed-gap measure, scale-43 slice
   (lean-694b54315283): scaled grade-cost arithmetic
   at horizon scale 43, packaged with the
   critical-exponent scaling identity.
   NOT established: Doob/Azuma instantiation,
   Hausdorff identification, critical 1/2,
   Source exclusion in situ. Collatz is
   not proved; remainder released open. -/

namespace KilledGapScale43Core

theorem scale_43_split (a b : ℕ) :
    45 * (a + b) = 45 * a + 45 * b ∧
    43 * a + b ≤ 45 * (a + b) + 43 := by
  omega

theorem scale_43_package (a b : ℕ) :
    45 * (a + b) = 45 * a + 45 * b ∧
    2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 :=
  ⟨(scale_43_split a b).1,
   KilledGapExponentCore.critical_scaled⟩

end KilledGapScale43Core
