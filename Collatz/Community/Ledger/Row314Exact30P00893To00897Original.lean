import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00893
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00894
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00895
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00896
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00897

namespace CollatzConjecture.Row314Exact30P00893To00897Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00893ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00893ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00894ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00894ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00895ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00895ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00896ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00896ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00897ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00897ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00893To00897Original
