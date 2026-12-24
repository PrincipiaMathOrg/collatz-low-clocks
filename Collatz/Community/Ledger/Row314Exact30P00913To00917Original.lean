import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00913
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00914
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00915
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00916
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00917

namespace CollatzConjecture.Row314Exact30P00913To00917Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00913ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00913ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00914ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00914ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00915ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00915ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00916ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00916ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00917ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00917ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00913To00917Original
