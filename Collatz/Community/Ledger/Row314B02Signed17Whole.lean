import Collatz.Community.Ledger.Row314B02SignedGuard
import Collatz.Community.Ledger.Row314B02WholeSeam

namespace CollatzConjecture.Row314B02Signed17Whole

open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open ThreeLowPairRank (Q)
set_option autoImplicit false

theorem original (t : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (below : Below old P (207540370+603979776*t)) : Q P (207540370+603979776*t) :=
  Row314B02SignedGuard.of_carry t inv below (fun j prior => Row314B02WholeSeam.original j inv prior)

#print axioms original
end CollatzConjecture.Row314B02Signed17Whole
