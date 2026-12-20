import Collatz.Community.Ledger.Row314Exact30SignedPortfolio
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314Exact30ByteContacts
open Row314Common13OddTraces (Pair Ports allowed)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (intercept slope Verified)

def after (h : Nat) (p : Pair) : Option Ports := do
  let lo ← Row314VolunteerAffineByteReplay.replay h p.1 p.2
  let hi ← Row314VolunteerAffineByteReplay.replay h (9*p.1-1) (9*p.2)
  return ⟨lo,hi⟩

theorem after_eq (h : Nat) (p : Pair) : after h p = Row314Common13OddTraces.after h p := by
  simp only [after, Row314VolunteerAffineByteReplay.replay_eq_run, Row314Common13OddTraces.after]

def checked (e : Entry) : Bool :=
  match after e.sourceClock (Row314Common13OddTraces.source intercept slope e),
      after e.donorClock (Row314Common13OddTraces.donor e) with
  | some s, some d =>
    decide (s.lower=(if e.crossed then d.upper else d.lower)) &&
      allowed true 42 e s.upper (if e.crossed then d.lower else d.upper)
  | _,_ => false

theorem checked_eq (e : Entry) : checked e = Row314Common13OddTraces.checked intercept slope 42 true e := by
  simp only [checked,after_eq,Row314Common13OddTraces.checked]
  cases hs : Row314Common13OddTraces.after e.sourceClock (Row314Common13OddTraces.source intercept slope e) <;>
    cases hd : Row314Common13OddTraces.after e.donorClock (Row314Common13OddTraces.donor e) <;> rfl

theorem original_ticket {e : Entry} (affordable : e.valid intercept slope = true)
    (price : ∀ k, Row314RunOneSourceOriginal.stock (e.toTicket.donor k) ≤ e.fee*e.toTicket.donor k)
    (paths : checked e = true) : Verified e :=
  ⟨affordable,price,(checked_eq e).symm.trans paths⟩

#print axioms checked_eq
#print axioms original_ticket
end CollatzConjecture.Row314Exact30ByteContacts
