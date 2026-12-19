import Collatz.Community.Ledger.ModNineSteeringCore

/-! Kernel check of the steering cells with `a ≡ 0 (mod 9)` and `b mod 9 < 5`. -/
namespace CollatzConjecture.ModNineSteeringSlice0a
open ModNineSteering

theorem slice : ∀ rb < 5, cellOK 0 rb = true := by decide +kernel

#print axioms slice
end CollatzConjecture.ModNineSteeringSlice0a
