import Collatz.Community.Ledger.Row314Exact30PortableChecks
import Collatz.Community.Ledger.Row314Exact30WalletPage

namespace CollatzConjecture.Row314Exact30PortableOriginal
open Row314Common13WalletAffine (Ray)
open Row314Common13TicketData (Entry)
open Row314Exact30WalletPage (Coupon Price)
open Row314Exact30PortableChecks (Pair)

def eraseEntry (e : Entry) : Row314Exact30PortableChecks.Entry :=
  ⟨e.word,e.modulus,e.offset,e.binaryStride,e.signs,e.donorBase,e.donorStep,e.fee,
   e.crossed,e.sourceClock,e.donorClock,e.configuration,e.wallet⟩

def eraseRay (r : Ray) : Row314Exact30PortableChecks.Ray := ⟨r.base,r.step,r.rate⟩
def erasePrice (p : Price) : Row314Exact30PortableChecks.Ray := eraseRay p.val
def eraseCoupon (c : Coupon) : Row314Exact30PortableChecks.Coupon := ⟨c.price,eraseEntry c.entry⟩

private theorem run_eq (n a b : Nat) :
    Row314AffineWordReplay.run n a b = Row314Exact30PortableChecks.run n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Row314AffineWordReplay.run,Row314Exact30PortableChecks.run,ih]

private def zipPorts (l u : Option Pair) : Option Row314Common13OddTraces.Ports := do
  let lower ← l
  let upper ← u
  return ⟨lower,upper⟩

private theorem after_eq (h : Nat) (p : Pair) :
    Row314Common13OddTraces.after h p =
      zipPorts (Row314Exact30PortableChecks.run h p.1 p.2)
        (Row314Exact30PortableChecks.run h (9*p.1-1) (9*p.2)) := by
  simp only [Row314Common13OddTraces.after,zipPorts,run_eq]

private theorem compareOptions (e : Entry) (l u d v : Option Pair) :
    (match l,u,d,v with
     | some ll,some uu,some dd,some vv =>
       decide (ll=(if e.crossed then vv else dd)) &&
         Row314Exact30PortableChecks.allowed (eraseEntry e) uu (if e.crossed then dd else vv)
     | _,_,_,_ => false) =
    (match zipPorts l u,zipPorts d v with
     | some s,some t =>
       decide (s.lower=(if e.crossed then t.upper else t.lower)) &&
         Row314Common13OddTraces.allowed true 42 e s.upper (if e.crossed then t.lower else t.upper)
     | _,_ => false) := by
  cases l <;> cases u <;> cases d <;> cases v <;> rfl

theorem contacts (e : Entry) :
    Row314Exact30PortableChecks.contacts (eraseEntry e) =
      Row314Common13OddTraces.checked Row314Exact30SignedPortfolio.intercept
        Row314Exact30SignedPortfolio.slope 42 true e := by
  unfold Row314Exact30PortableChecks.contacts Row314Common13OddTraces.checked
  simp only [after_eq]
  exact compareOptions e _ _ _ _

theorem valid (r : Ray) (e : Entry) :
    ((Row314Exact30PortableChecks.affordable (eraseEntry e) &&
      Row314Exact30PortableChecks.accepts (eraseRay r) (eraseEntry e)) &&
      Row314Exact30PortableChecks.contacts (eraseEntry e)) =
      Row314Exact30RegisteredPages.valid r e := by
  rw [contacts]
  rfl

theorem check (prices : Array Price) (c : Coupon) :
    Row314Exact30PortableChecks.check (prices.map erasePrice) (eraseCoupon c) =
      Row314Exact30WalletPage.check prices c := by
  unfold Row314Exact30PortableChecks.check Row314Exact30WalletPage.check
  simp only [eraseCoupon,Array.getElem?_map]
  cases h : prices[c.price]? with
  | none => rfl
  | some p => exact valid p.val c.entry

theorem page (prices : Array Price) (items : List Coupon) :
    (items.map eraseCoupon).all (Row314Exact30PortableChecks.check (prices.map erasePrice)) =
      items.all (Row314Exact30WalletPage.check prices) := by
  induction items with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,List.all_cons,check,ih]

#print axioms contacts
#print axioms check
#print axioms page
end CollatzConjecture.Row314Exact30PortableOriginal
