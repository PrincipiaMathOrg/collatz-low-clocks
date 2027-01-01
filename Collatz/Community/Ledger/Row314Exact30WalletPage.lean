import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Exact30InteriorBuyer

namespace CollatzConjecture.Row314Exact30WalletPage
open Row314Common13WalletAffine (Ray Registered)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified physical)
open Row314Exact30InteriorBuyer (markedIndex)
open Row314Exact30OriginalClient (buyer)

abbrev Price := { r : Ray // Registered r }

structure Coupon where
  price : Nat
  entry : Entry

def check (prices : Array Price) (c : Coupon) : Bool :=
  match prices[c.price]? with
  | none => false
  | some p => Row314Exact30RegisteredPages.valid p.val c.entry

theorem verified {prices : Array Price} {c : Coupon} (h : check prices c = true) :
    Verified c.entry := by
  cases found : prices[c.price]? with
  | none => simp [check, found] at h
  | some p =>
    exact Row314Exact30RegisteredPages.verified p.property (by simpa [check,found] using h)

theorem original {prices : Array Price} {cs : List Coupon} (h : cs.all (check prices) = true)
    {c : Coupon} (mem : c ∈ cs) (k : Nat)
    (admitted : c.entry.signs.testBit (physical (c.entry.first + c.entry.stride*k)) = true)
    {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (markedIndex (c.entry.first + c.entry.stride*k)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (c.entry.first + c.entry.stride*k))) :=
  Row314Exact30InteriorBuyer.at_buyer
    (Row314Exact30SignedPortfolio.witness c.entry (verified (List.all_eq_true.mp h c mem)) k admitted)
    inv prior

#print axioms verified
#print axioms original
end CollatzConjecture.Row314Exact30WalletPage
