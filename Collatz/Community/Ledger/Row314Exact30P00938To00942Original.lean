import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00938
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00939
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00940
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00941
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00942

namespace CollatzConjecture.Row314Exact30P00938To00942Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00938ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00938ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00939ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00939ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00940ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00940ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00941ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00941ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00942ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00942ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00938To00942Original
