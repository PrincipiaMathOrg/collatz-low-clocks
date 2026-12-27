import Collatz.Community.Ledger.Row314B08PricedNegativeCentres
import Collatz.Community.Ledger.Row314B08GateFourGraphOriginal

namespace CollatzConjecture.Row314B08PricedNegativeOriginal
open Row314B08PricedNegativeCentres
open Axis36OddGate (Agree)
open Axis36ReturnPrice (buyer)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)

theorem pole10 (n : ℕ) {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    (below : Below old P (buyer (Pole10.row n))) : Agree P (buyer (Pole10.row n)) :=
  Pole10.original Row314B08GateFourGraph.unmarked n inv below

#print axioms pole10

theorem pole28 (n : ℕ) {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    (below : Below old P (buyer (Pole28.row n))) : Agree P (buyer (Pole28.row n)) :=
  Pole28.original Row314B08GateFourGraph.unmarked n inv below

#print axioms pole28
end CollatzConjecture.Row314B08PricedNegativeOriginal
