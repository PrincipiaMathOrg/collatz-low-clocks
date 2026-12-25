import Collatz.Community.Ledger.Row314Exact30CoupledRays
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00908
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00909
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00910
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00911
import Collatz.Community.Ledger.Row314Exact30SingleOriginalP00912

namespace CollatzConjecture.Row314Exact30P00908To00912Original
open Row314Exact30CoupledRays (Page On domains)
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)

def pages : List Page := [
  ⟨Row314Exact30Physical32D542D647Page00908ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00908ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00909ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00909ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00910ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00910ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00911ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00911ViaPortable.authentic h⟩,
  ⟨Row314Exact30Physical32D542D647Page00912ViaPortable.coupons,fun _ h => Row314Exact30Physical32D542D647Page00912ViaPortable.authentic h⟩]

theorem original {t : Nat} (inside : On (domains pages []) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) :=
  Row314Exact30CoupledRays.original inside inv prior

#print axioms original
end CollatzConjecture.Row314Exact30P00908To00912Original
