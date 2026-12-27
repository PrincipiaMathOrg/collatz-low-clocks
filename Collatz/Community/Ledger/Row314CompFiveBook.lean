import Collatz.Community.Ledger.Row314CompFiveData
import Collatz.Community.Ledger.Row314CompFiveSelector

namespace CollatzConjecture.Row314CompFiveBook

open Row314EnvelopeFootprint (Buyer)

/-- The finite certificate covers every member of the companion-five family.
The buyer can purchase only native, protected-safe height-one donors. -/
theorem pay {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) (t : ℕ)
    (buy : Buyer Row314CompFiveData.Foot P (Row314CompFiveSelector.cap*(2098+2304*t))) :
    P (2098+2304*t) ↔ P (9*(2098+2304*t)-1) :=
  Row314CompFiveSelector.pay (Row314CompFiveData.paid inv) t buy

#print axioms pay
end CollatzConjecture.Row314CompFiveBook
