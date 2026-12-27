import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00953
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00954
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00955
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00956
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00957

namespace CollatzConjecture.Row314Exact30P00953To00957Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00953ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00953ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00954ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00954ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00955ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00955ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00956ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00956ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00957ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00957ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00953To00957Original
