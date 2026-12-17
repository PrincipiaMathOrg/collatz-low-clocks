import Collatz.Community.Ledger.Row314RegisteredPortRestriction
import Collatz.Community.Ledger.Row314Exact30SignedPortfolio

namespace CollatzConjecture.Row314Exact30SourceTemplates
open Row314Common13OddTraces (Ports after source)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (intercept slope)
open Row314RegisteredPortRestriction (select)

/-- Both actual issuer ports before selecting a donor's ternary progression. -/
def ports27 : Ports := ⟨(103254266897633, 114254951251968), (225817081705119746, 249875578388054016)⟩
theorem initial27 : after 27 (intercept,slope) = some ports27 := by rfl

def ports40 : Ports := ⟨(248090055584248, 274521509459532), (20095294502323279, 22236242266222092)⟩
theorem initial40 : after 40 (intercept,slope) = some ports40 := by rfl

def ports42 : Ports := ⟨(62022513896062, 68630377364883), (45214412630227379, 50031545098999707)⟩
theorem initial42 : after 42 (intercept,slope) = some ports42 := by rfl

def lookup : Nat → Option Ports
  | 27 => some ports27
  | 40 => some ports40
  | 42 => some ports42
  | _ => none

theorem authentic {h : Nat} {p : Ports} (found : lookup h = some p) :
    after h (intercept,slope) = some p := by
  unfold lookup at found
  split at found
  · cases found
    exact initial27
  · cases found
    exact initial40
  · cases found
    exact initial42
  · contradiction

/-- One checked issuer trace covers every natural start and stride at this clock. -/
def forEntry (e : Entry) : Option Ports :=
  (lookup e.sourceClock).map (fun p => Row314RegisteredPortRestriction.Ports.selectBoth p e.first e.stride)

theorem entry_ports {e : Entry} {p : Ports} (ok : forEntry e = some p) :
    after e.sourceClock (source intercept slope e) = some p := by
  cases got : lookup e.sourceClock with
  | none => simp [forEntry,got] at ok
  | some q =>
    have eqn : Row314RegisteredPortRestriction.Ports.selectBoth q e.first e.stride = p := by
      simpa [forEntry,got] using ok
    subst p
    exact Row314RegisteredPortRestriction.both (by decide : 0 < intercept)
      (authentic got) e.first e.stride

#print axioms entry_ports
end CollatzConjecture.Row314Exact30SourceTemplates
