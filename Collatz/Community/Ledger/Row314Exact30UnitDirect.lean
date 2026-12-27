import Collatz.Community.Ledger.Row314Exact30ByteContacts
import Collatz.Community.Ledger.Row314Exact30InteriorBuyer

namespace CollatzConjecture.Row314Exact30UnitDirect
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (intercept slope physical)
open Row314Exact30OriginalClient (source buyer)
open Row314Exact30InteriorBuyer (markedIndex at_buyer)
open Row314RunOneSourceOriginal (stock)
open Row314RunOneSourceOriginalClient (Witness)

/-- A whole original fee-one registration. -/
structure UnitWallet where
  base : Nat
  step : Nat
  original : ∀ j, stock (base + step*j) = base + step*j

/-- The donor uses the original wallet index `index + advance*k`.
The last word is twice its ordinary clock plus its crossed-position bit. -/
structure Cell where
  first : Nat
  period : Nat
  wallet : Nat
  index : Nat
  advance : Nat
  clockAndCross : Nat

def entry (book : Nat → UnitWallet) (c : Cell) : Entry :=
  let w := book c.wallet
  ⟨c.first,c.period,0,1,3,w.base+w.step*c.index,w.step*c.advance,1,
   c.clockAndCross%2 == 1,40,c.clockAndCross/2,1,0⟩

def check (book : Nat → UnitWallet) (c : Cell) : Bool :=
  let e := entry book c
  e.valid intercept slope && Row314Exact30ByteContacts.checked e

theorem original_price (book : Nat → UnitWallet) (c : Cell) (k : Nat) :
    stock ((entry book c).toTicket.donor k) = (entry book c).toTicket.donor k := by
  let w := book c.wallet
  change stock ((w.base+w.step*c.index)+(w.step*c.advance)*k) =
    (w.base+w.step*c.index)+(w.step*c.advance)*k
  rw [show (w.base+w.step*c.index)+(w.step*c.advance)*k =
    w.base+w.step*(c.index+c.advance*k) by ring, w.original]

theorem paid {book : Nat → UnitWallet} {c : Cell} (h : check book c = true)
    (k : Nat) : Witness (source (c.first+c.period*k)) := by
  let e := entry book c
  have h' : e.valid intercept slope = true ∧ Row314Exact30ByteContacts.checked e = true :=
    by simpa only [check, Bool.and_eq_true] using h
  have reg (n : Nat) : stock (e.toTicket.donor n) ≤ e.fee*e.toTicket.donor n := by
    change stock (e.toTicket.donor n) ≤ 1*e.toTicket.donor n
    rw [Nat.one_mul]
    exact (original_price book c n).le
  let t := c.first+c.period*k
  have geom : e.first+e.stride*k = t := by
    change (0 + 1 * c.first) + (1 * c.period) * k = c.first + c.period * k
    rw [Nat.zero_add, Nat.one_mul, Nat.one_mul]
  have h2 : physical t < 2 := (Row314Common13UpperPorts.sign ((shortcutStep^[42]) (9*source t-1))).isLt
  have bits : (3 : Nat).testBit (physical t) = true := by
    by_cases zero : physical t = 0
    · simpa only [zero] using (show (3 : Nat).testBit 0 = true by decide)
    · have one : physical t = 1 := by omega
      simpa only [one] using (show (3 : Nat).testBit 1 = true by decide)
  have admitted : e.signs.testBit (physical (e.first+e.stride*k)) = true := by
    rw [geom]
    exact bits
  simpa only [geom] using Row314Exact30SignedPortfolio.witness e
    (Row314Exact30ByteContacts.original_ticket h'.1 reg h'.2) k admitted

abbrev Page (book : Nat → UnitWallet) := {cells : List Cell // cells.all (check book) = true}

def Covered {book : Nat → UnitWallet} (pages : List (Page book)) (t : Nat) : Prop :=
  ∃ p ∈ pages, ∃ c ∈ p.val, ∃ k : Nat, t = c.first+c.period*k

theorem original {book : Nat → UnitWallet} {pages : List (Page book)} {t : Nat}
    (inside : Covered pages t) {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) := by
  obtain ⟨p,_,c,hc,k,rfl⟩ := inside
  exact at_buyer (paid (List.all_eq_true.mp p.property c hc) k) inv prior

#print axioms original_price
#print axioms paid
#print axioms original
end CollatzConjecture.Row314Exact30UnitDirect
