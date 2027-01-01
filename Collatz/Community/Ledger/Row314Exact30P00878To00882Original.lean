import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00878
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00879
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00880
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00881
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00882

namespace CollatzConjecture.Row314Exact30P00878To00882Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00878ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00878ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00879ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00879ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00880ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00880ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00881ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00881ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00882ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00882ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00878To00882Original
