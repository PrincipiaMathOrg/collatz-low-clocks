import Collatz.Community.Ledger.Row314B08OppositeHalfClique
import Collatz.Community.Ledger.Row314B08GateFourGraphOriginal

namespace CollatzConjecture.Row314B08EarlierCliquesOriginal
open Axis36OddGate (Agree)
open Axis36ReturnPrice (buyer)
open Row314B08FiveHeads (LowerPort UpperPort val lower upper)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
set_option autoImplicit false

theorem native {w v : ℕ} (lt : w < v) (l : LowerPort) (u : UpperPort)
    (a b : Row314B08EarlierFiveClique.Port)
    (lo : ShortcutMeets (val (lower l) v) (Row314B08EarlierFiveClique.atPort a w))
    (hi : ShortcutMeets (val (upper u) v) (Row314B08EarlierFiveClique.atPort b w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P (buyer v)) :
    Agree P (buyer v) :=
  Row314B08EarlierFiveClique.original Row314B08GateFourGraph.unmarked lt l u a b lo hi inv below

theorem opposite {w v : ℕ} (cap : w ≤ 4*v+2) (l : LowerPort) (u : UpperPort)
    (a b : Row314B08OppositeHalfClique.Port)
    (lo : ShortcutMeets (val (lower l) v) (Row314B08OppositeHalfClique.atPort a w))
    (hi : ShortcutMeets (val (upper u) v) (Row314B08OppositeHalfClique.atPort b w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P (buyer v)) :
    Agree P (buyer v) :=
  Row314B08OppositeHalfClique.original Row314B08GateFourGraph.unmarked cap l u a b lo hi inv below

#print axioms native
#print axioms opposite
end CollatzConjecture.Row314B08EarlierCliquesOriginal
