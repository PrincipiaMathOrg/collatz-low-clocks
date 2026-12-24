import Collatz.Community.Ledger.Row314B08GateFourGraphOriginal
import Collatz.Community.Ledger.Row314B08SixArms

namespace CollatzConjecture.Row314B08SixArmsOriginalBuyer
open Axis36OddGate (Agree N)
open Axis36ReturnPrice (buyer)
open Row314B08SixArms (Y2 Y3)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
set_option autoImplicit false

theorem original (v : ℕ)
    (meet : ShortcutMeets (N v) (Y2 v) ∨ ShortcutMeets (N v) (Y3 v))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer v)) : Agree P (buyer v) :=
  Row314B08SixArms.original Row314B08GateFourGraph.unmarked v meet inv below

#print axioms original
end CollatzConjecture.Row314B08SixArmsOriginalBuyer
