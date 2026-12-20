import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw53Whole38298
import Collatz.Community.Ledger.Row314Raw53Whole37563
import Collatz.Community.Ledger.Row314Raw53Whole100203
import Collatz.Community.Ledger.Row314Raw53Whole10277450
import Collatz.Community.Ledger.Row314Raw53Original127148
import Collatz.Community.Ledger.Row314Raw53Original168971

namespace CollatzConjecture.Row314CommonRawNamed1
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def licensed (v : Nat) : Prop :=
  v % 59049 = 27 ∨
  v % 177147 = 57756 ∨
  v % 177147 = 47334 ∨
  v % 14348907 = 1168895 ∨
  v % 177147 = 31454 ∨
  v % 177147 = 66797

theorem at_raw (v : Nat) (hit : licensed v) : Paid (sourceIndex v) := by
  unfold licensed at hit
  rcases hit with h | h | h | h | h | h
  · apply Row314CommonRawOriginal.transport v 27 59049 38298 30 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53Whole38298.original j inv prior
  · apply Row314CommonRawOriginal.transport v 57756 177147 37563 21367 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53Whole37563.raw_original j inv prior
  · apply Row314CommonRawOriginal.transport v 47334 177147 100203 17511 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53Whole100203.raw_original j inv prior
  · apply Row314CommonRawOriginal.transport v 1168895 14348907 10277450 5338 (by decide +kernel) h
    intro j P inv prior
    exact  Row314Raw53Whole10277450.raw_original (10277450+14348907*j) (by omega) inv prior
  · apply Row314CommonRawOriginal.transport v 31454 177147 127148 11636 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53Original127148.raw_original j inv prior
  · apply Row314CommonRawOriginal.transport v 66797 177147 168971 24711 (by decide +kernel) h
    intro j P inv prior
    exact Row314Raw53Original168971.raw_original j inv prior

end CollatzConjecture.Row314CommonRawNamed1
#print axioms CollatzConjecture.Row314CommonRawNamed1.at_raw
