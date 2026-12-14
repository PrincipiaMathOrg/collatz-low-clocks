import Collatz.Community.Ledger.ModNineSteeringCore

/-! Kernel check of the steering cells with `a ≡ 4 (mod 9)`, every `b mod 9`. -/
namespace CollatzConjecture.ModNineSteeringSlice4
open ModNineSteering

theorem slice : ∀ rb < 9, cellOK 4 rb = true := by decide +kernel

#print axioms slice
end CollatzConjecture.ModNineSteeringSlice4
