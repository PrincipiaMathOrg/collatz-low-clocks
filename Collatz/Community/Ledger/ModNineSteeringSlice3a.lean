import Collatz.Community.Ledger.ModNineSteeringCore

/-! Kernel check of the steering cells with `a ≡ 3 (mod 9)` and `b mod 9 < 5`. -/
namespace CollatzConjecture.ModNineSteeringSlice3a
open ModNineSteering

theorem slice : ∀ rb < 5, cellOK 3 rb = true := by decide +kernel

#print axioms slice
end CollatzConjecture.ModNineSteeringSlice3a
