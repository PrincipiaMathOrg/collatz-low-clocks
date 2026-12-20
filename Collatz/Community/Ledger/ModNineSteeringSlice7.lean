import Collatz.Community.Ledger.ModNineSteeringCore

/-! Kernel check of the steering cells with `a ≡ 7 (mod 9)`, every `b mod 9`. -/
namespace CollatzConjecture.ModNineSteeringSlice7
open ModNineSteering

theorem slice : ∀ rb < 9, cellOK 7 rb = true := by decide +kernel

#print axioms slice
end CollatzConjecture.ModNineSteeringSlice7
