import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00898
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00899
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00900
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00901
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00902

namespace CollatzConjecture.Row314Exact30P00898To00902Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00898ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00898ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00899ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00899ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00900ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00900ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00901ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00901ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00902ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00902ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00898To00902Original
