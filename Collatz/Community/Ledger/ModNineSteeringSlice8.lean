import Collatz.Community.Ledger.ModNineSteeringCore

/-! Kernel check of the steering cells with `a ≡ 8 (mod 9)`, every `b mod 9`. -/
namespace CollatzConjecture.ModNineSteeringSlice8
open ModNineSteering

theorem slice : ∀ rb < 9, cellOK 8 rb = true := by decide +kernel

#print axioms slice
end CollatzConjecture.ModNineSteeringSlice8
