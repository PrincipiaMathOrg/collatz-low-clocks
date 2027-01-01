import Collatz.Community.Ledger.ModNineSteeringCore

/-! Kernel check of the steering cells with `a ≡ 6 (mod 9)` and `b mod 9 < 5`. -/
namespace CollatzConjecture.ModNineSteeringSlice6a
open ModNineSteering

theorem slice : ∀ rb < 5, cellOK 6 rb = true := by decide +kernel

#print axioms slice
end CollatzConjecture.ModNineSteeringSlice6a
