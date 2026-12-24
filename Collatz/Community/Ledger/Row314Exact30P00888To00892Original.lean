import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00888
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00889
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00890
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00891
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00892

namespace CollatzConjecture.Row314Exact30P00888To00892Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00888ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00888ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00889ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00889ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00890ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00890ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00891ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00891ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00892ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00892ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00888To00892Original
