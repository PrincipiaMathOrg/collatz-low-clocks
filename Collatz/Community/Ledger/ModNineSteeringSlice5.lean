import Collatz.Community.Ledger.ModNineSteeringCore

/-! Kernel check of the steering cells with `a ≡ 5 (mod 9)`, every `b mod 9`. -/
namespace CollatzConjecture.ModNineSteeringSlice5
open ModNineSteering

theorem slice : ∀ rb < 9, cellOK 5 rb = true := by decide +kernel

#print axioms slice
end CollatzConjecture.ModNineSteeringSlice5
