import Collatz.Community.Ledger.Row314Signed69DPaidCore

namespace CollatzConjecture.Row314Signed69DOffers
open Row314B02OddPaths (Line comp)
open Row314RegisteredPathCover (Loan)
open Row314Signed69DPaidCore
set_option autoImplicit false

structure Offer where
  slot : Slot
  index : Line
  clock : ℕ

def ticket (address : Line) (extra : ℕ) (backward : Bool) (w : Offer) : Loan Slot :=
  ⟨w.slot,comp w.index address,w.clock+extra,backward⟩

def x0 : Offer := ⟨.w775,(516005301688456,562949953421312),83⟩
def x1 : Offer := ⟨.w11175,(61512625,67108864),84⟩
def x2 : Offer := ⟨.w11174,(61512625,67108864),74⟩
end CollatzConjecture.Row314Signed69DOffers
