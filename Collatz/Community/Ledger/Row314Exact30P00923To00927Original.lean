import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00923
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00924
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00925
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00926
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00927

namespace CollatzConjecture.Row314Exact30P00923To00927Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00923ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00923ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00924ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00924ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00925ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00925ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00926ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00926ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00927ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00927ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00923To00927Original
