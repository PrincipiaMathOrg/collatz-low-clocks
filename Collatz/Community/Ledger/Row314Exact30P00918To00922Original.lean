import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00918
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00919
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00920
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00921
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00922

namespace CollatzConjecture.Row314Exact30P00918To00922Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00918ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00918ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00919ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00919ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00920ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00920ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00921ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00921ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00922ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00922ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00918To00922Original
