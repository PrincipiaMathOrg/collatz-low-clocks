import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00948
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00949
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00950
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00951
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00952

namespace CollatzConjecture.Row314Exact30P00948To00952Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00948ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00948ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00949ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00949ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00950ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00950ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00951ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00951ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00952ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00952ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00948To00952Original
