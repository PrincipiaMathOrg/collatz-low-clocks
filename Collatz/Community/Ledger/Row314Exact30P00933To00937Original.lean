import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00933
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00934
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00935
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00936
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00937

namespace CollatzConjecture.Row314Exact30P00933To00937Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00933ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00933ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00934ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00934ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00935ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00935ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00936ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00936ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00937ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00937ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00933To00937Original
