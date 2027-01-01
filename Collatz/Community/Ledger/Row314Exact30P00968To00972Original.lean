import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00968
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00969
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00970
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00971
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00972

namespace CollatzConjecture.Row314Exact30P00968To00972Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00968ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00968ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00969ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00969ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00970ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00970ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00971ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00971ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00972ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00972ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00968To00972Original
