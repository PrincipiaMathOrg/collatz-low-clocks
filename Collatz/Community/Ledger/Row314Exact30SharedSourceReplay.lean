import Collatz.Community.Ledger.Row314Exact30SourceTemplates
import Collatz.Community.Ledger.Row314Exact30ByteContacts

namespace CollatzConjecture.Row314Exact30SharedSourceReplay

open Row314Common13TicketData (Entry)
open Row314Common13OddTraces (Ports donor allowed)
open Row314Exact30SignedPortfolio (Verified intercept slope)

/-- Compare a registered donor with the original issuer heads at the selected clock. -/
def check (e : Entry) : Bool :=
  match Row314Exact30SourceTemplates.forEntry e, Row314Exact30ByteContacts.after e.donorClock (donor e) with
  | some s, some d =>
    decide (s.lower = (if e.crossed then d.upper else d.lower)) &&
      allowed true 42 e s.upper (if e.crossed then d.lower else d.upper)
  | _, _ => false

theorem contacts {e : Entry} (ok : check e = true) :
    Row314Common13OddTraces.checked intercept slope 42 true e = true := by
  cases hs : Row314Exact30SourceTemplates.forEntry e with
  | none => simp only [check, hs, Bool.false_eq_true] at ok
  | some s =>
    have original := Row314Exact30SourceTemplates.entry_ports hs
    cases hd : Row314Exact30ByteContacts.after e.donorClock (donor e) with
    | none => simp only [check, hs, hd, Bool.false_eq_true] at ok
    | some d =>
      rw [Row314Exact30ByteContacts.after_eq] at hd
      simp only [check, hs, Row314Exact30ByteContacts.after_eq, hd] at ok
      simpa only [Row314Common13OddTraces.checked, original, hd] using ok

theorem verified {e : Entry} (affordable : e.valid intercept slope = true)
    (price : ∀ k, Row314RunOneSourceOriginal.stock (e.toTicket.donor k) ≤ e.fee * e.toTicket.donor k)
    (checked : check e = true) : Verified e :=
  ⟨affordable, price, contacts checked⟩

#print axioms contacts
#print axioms verified
end CollatzConjecture.Row314Exact30SharedSourceReplay
