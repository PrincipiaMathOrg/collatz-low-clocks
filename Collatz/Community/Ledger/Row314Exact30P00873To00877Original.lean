import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00873
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00874
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00875
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00876
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00877

namespace CollatzConjecture.Row314Exact30P00873To00877Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00873ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00873ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00874ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00874ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00875ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00875ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00876ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00876ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00877ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00877ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00873To00877Original
