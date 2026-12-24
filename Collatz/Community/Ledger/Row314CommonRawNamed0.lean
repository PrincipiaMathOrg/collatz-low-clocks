import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw53FourOriginalProgressions
import Collatz.Community.Ledger.Row314Raw24NineTritBuyers
import Collatz.Community.Ledger.Row314Raw53EarlyDirectBuyers

namespace CollatzConjecture.Row314CommonRawNamed0
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def licensed (v : Nat) : Prop :=
  v % 19683 = 10491 ∨
  v % 19683 = 12044 ∨
  v % 19683 = 2039 ∨
  v % 19683 = 8221 ∨
  v % 19683 = 7026 ∨
  v % 19683 = 10623 ∨
  v % 19683 = 8804 ∨
  v % 19683 = 2243 ∨
  v % 19683 = 8957 ∨
  v % 19683 = 16708 ∨
  v % 531441 = 98101 ∨
  v % 531441 = 453444 ∨
  v % 531441 = 490683 ∨
  v % 531441 = 294385

theorem at_raw (v : Nat) (hit : licensed v) : Paid (sourceIndex v) := by
  unfold licensed at hit
  rcases hit with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · apply Row314CommonRawOriginal.transport v 10491 19683 11916 34932 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53FourOriginalProgressions.original 11916 (by decide +kernel) j inv prior
  · apply Row314CommonRawOriginal.transport v 12044 19683 8531 40103 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53FourOriginalProgressions.original 8531 (by decide +kernel) j inv prior
  · apply Row314CommonRawOriginal.transport v 2039 19683 947 6791 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53FourOriginalProgressions.original 947 (by decide +kernel) j inv prior
  · apply Row314CommonRawOriginal.transport v 8221 19683 9310 27374 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53FourOriginalProgressions.original 9310 (by decide +kernel) j inv prior
  · apply Row314CommonRawOriginal.transport v 7026 19683 12447 23395 (by decide +kernel) h
    intro j P inv prior
    exact  Row314Raw24NineTritBuyers.original 12447 j (by decide +kernel) inv prior
  · apply Row314CommonRawOriginal.transport v 10623 19683 2148 35372 (by decide +kernel) h
    intro j P inv prior
    exact  Row314Raw24NineTritBuyers.original 2148 j (by decide +kernel) inv prior
  · apply Row314CommonRawOriginal.transport v 8804 19683 12095 29315 (by decide +kernel) h
    intro j P inv prior
    exact  Row314Raw24NineTritBuyers.original 12095 j (by decide +kernel) inv prior
  · apply Row314CommonRawOriginal.transport v 2243 19683 5534 7470 (by decide +kernel) h
    intro j P inv prior
    exact  Row314Raw24NineTritBuyers.original 5534 j (by decide +kernel) inv prior
  · apply Row314CommonRawOriginal.transport v 8957 19683 773 29825 (by decide +kernel) h
    intro j P inv prior
    exact  Row314Raw24NineTritBuyers.original 773 j (by decide +kernel) inv prior
  · apply Row314CommonRawOriginal.transport v 16708 19683 11128 55632 (by decide +kernel) h
    intro j P inv prior
    exact  Row314Raw24NineTritBuyers.original 11128 j (by decide +kernel) inv prior
  · apply Row314CommonRawOriginal.transport v 98101 531441 345655 12097 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53EarlyDirectBuyers.selected_original 345655 (by decide +kernel) j inv prior
  · apply Row314CommonRawOriginal.transport v 453444 531441 359883 55917 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53EarlyDirectBuyers.selected_original 359883 (by decide +kernel) j inv prior
  · apply Row314CommonRawOriginal.transport v 490683 531441 477915 60509 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53EarlyDirectBuyers.selected_original 477915 (by decide +kernel) j inv prior
  · apply Row314CommonRawOriginal.transport v 294385 531441 484474 36302 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53EarlyDirectBuyers.selected_original 484474 (by decide +kernel) j inv prior

end CollatzConjecture.Row314CommonRawNamed0
#print axioms CollatzConjecture.Row314CommonRawNamed0.at_raw
