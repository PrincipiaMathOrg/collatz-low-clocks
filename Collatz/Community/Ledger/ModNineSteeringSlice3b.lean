import Collatz.Community.Ledger.ModNineSteeringCore

/-! Kernel check of the steering cells with `a ≡ 3 (mod 9)` and `b mod 9 ≥ 5`. -/
namespace CollatzConjecture.ModNineSteeringSlice3b
open ModNineSteering

theorem slice : ∀ rb < 4, cellOK 3 (rb + 5) = true := by decide +kernel

#print axioms slice
end CollatzConjecture.ModNineSteeringSlice3b
