import Collatz.Community.Ledger.Row314Signed69FPaidCore

namespace CollatzConjecture.Row314Signed69FOffers
open Row314B02OddPaths (Line comp)
open Row314RegisteredPathCover (Loan)
open Row314Signed69FPaidCore
set_option autoImplicit false

structure Offer where
  slot : Slot
  index : Line
  clock : ℕ

def ticket (address : Line) (extra : ℕ) (backward : Bool) (w : Offer) : Loan Slot :=
  ⟨w.slot,comp w.index address,w.clock+extra,backward⟩

def x0 : Offer := ⟨.w775,(15701741246600,281474976710656),82⟩
end CollatzConjecture.Row314Signed69FOffers
