import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00883
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00884
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00885
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00886
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00887

namespace CollatzConjecture.Row314Exact30P00883To00887Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00883ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00883ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00884ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00884ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00885ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00885ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00886ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00886ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00887ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00887ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00883To00887Original
