import Collatz.Community.Ledger.Row314Signed69EPaidCore

namespace CollatzConjecture.Row314Signed69EOffers
open Row314B02OddPaths (Line comp)
open Row314RegisteredPathCover (Loan)
open Row314Signed69EPaidCore
set_option autoImplicit false

structure Offer where
  slot : Slot
  index : Line
  clock : ℕ

def ticket (address : Line) (extra : ℕ) (backward : Bool) (w : Offer) : Loan Slot :=
  ⟨w.slot,comp w.index address,w.clock+extra,backward⟩

def x0 : Offer := ⟨.w775,(259776142743688,281474976710656),82⟩
def x1 : Offer := ⟨.w22,(2556586908812011327,2770135983297921024),72⟩
def x2 : Offer := ⟨.w11176,(30967729,33554432),80⟩
def x3 : Offer := ⟨.w11175,(30967729,33554432),78⟩
def x4 : Offer := ⟨.w11174,(30967729,33554432),73⟩
end CollatzConjecture.Row314Signed69EOffers
