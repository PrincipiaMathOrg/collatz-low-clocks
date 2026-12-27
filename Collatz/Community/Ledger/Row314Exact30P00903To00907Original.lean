import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00903
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00904
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00905
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00906
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00907

namespace CollatzConjecture.Row314Exact30P00903To00907Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00903ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00903ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00904ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00904ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00905ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00905ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00906ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00906ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00907ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00907ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00903To00907Original
