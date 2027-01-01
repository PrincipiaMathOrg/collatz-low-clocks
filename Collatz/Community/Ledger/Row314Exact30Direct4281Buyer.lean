import Collatz.Community.Ledger.Row314Exact30Direct4281Part4281
import Collatz.Community.Ledger.Row314Exact30Direct4281Part4286
import Collatz.Community.Ledger.Row314Exact30Direct4281Part4291
import Collatz.Community.Ledger.Row314Exact30Direct4281Part4296

namespace CollatzConjecture.Row314Exact30Direct4281Buyer
open Row314Exact30UnitDirect
open Row314Exact30Direct4281Wallets (book)
open Row314Exact30InteriorBuyer (markedIndex)
open Row314Exact30OriginalClient (buyer)

def pages : List (Page book) := Row314Exact30Direct4281Part4281.pages ++ Row314Exact30Direct4281Part4286.pages ++ Row314Exact30Direct4281Part4291.pages ++ Row314Exact30Direct4281Part4296.pages

def contains (t : Nat) : Bool :=
  pages.any fun p => p.val.any fun c => decide (t = c.first+c.period*((t-c.first)/c.period))

theorem original {t : Nat} (hit : contains t = true) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) := by
  obtain ⟨p, hp, inside⟩ := List.any_eq_true.mp hit
  obtain ⟨c, hc, value⟩ := List.any_eq_true.mp inside
  exact Row314Exact30UnitDirect.original ⟨p,hp,c,hc,_,of_decide_eq_true value⟩ inv prior

#print axioms original
end CollatzConjecture.Row314Exact30Direct4281Buyer
