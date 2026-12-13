import Collatz.Community.Ledger.ModNineSteeringCore

/-! Kernel check of the steering cells with `a ≡ 2 (mod 9)`, every `b mod 9`. -/
namespace CollatzConjecture.ModNineSteeringSlice2
open ModNineSteering

theorem slice : ∀ rb < 9, cellOK 2 rb = true := by decide +kernel

#print axioms slice
end CollatzConjecture.ModNineSteeringSlice2
