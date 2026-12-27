import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00928
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00929
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00930
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00931
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00932

namespace CollatzConjecture.Row314Exact30P00928To00932Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00928ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00928ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00929ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00929ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00930ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00930ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00931ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00931ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00932ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00932ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00928To00932Original
