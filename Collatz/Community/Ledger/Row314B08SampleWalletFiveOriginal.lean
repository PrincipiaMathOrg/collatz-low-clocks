import Collatz.Community.Ledger.Row314B08GateFourGraphOriginal
import Collatz.Community.Ledger.Row314B08SampleWalletFive

namespace CollatzConjecture.Row314B08SampleWalletFiveOriginal

open Axis36OddGate (Agree)
open Axis36ReturnPrice (buyer)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open Row314B08SampleWalletFive (sampleStraight sampleCrossed)

theorem originalStraight (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer (sampleStraight n))) :
    Agree P (buyer (sampleStraight n)) :=
  Row314B08SampleWalletFive.originalStraight Row314B08GateFourGraph.unmarked n inv below

theorem originalCrossed (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer (sampleCrossed n))) :
    Agree P (buyer (sampleCrossed n)) :=
  Row314B08SampleWalletFive.originalCrossed Row314B08GateFourGraph.unmarked n inv below

#print axioms originalStraight
#print axioms originalCrossed

end CollatzConjecture.Row314B08SampleWalletFiveOriginal
