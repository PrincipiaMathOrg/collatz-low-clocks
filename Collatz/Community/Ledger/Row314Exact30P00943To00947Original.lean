import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00943
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00944
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00945
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00946
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00947

namespace CollatzConjecture.Row314Exact30P00943To00947Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00943ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00943ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00944ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00944ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00945ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00945ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00946ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00946ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00947ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00947ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00943To00947Original
