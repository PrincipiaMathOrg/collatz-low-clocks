import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00963
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00964
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00965
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00966
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00967

namespace CollatzConjecture.Row314Exact30P00963To00967Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00963ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00963ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00964ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00964ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00965ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00965ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00966ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00966ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00967ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00967ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00963To00967Original
