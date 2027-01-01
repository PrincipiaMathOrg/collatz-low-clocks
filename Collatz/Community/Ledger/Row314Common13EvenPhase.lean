import Collatz.Community.Ledger.Row314Common13EvenDataEntries
import Collatz.Community.Ledger.Row314Common13EvenPhaseCore

namespace CollatzConjecture.Row314Common13EvenPhase
open Row314Common13TicketData (Entry)
open Row314CommonSignTrie (Ticket)
open Row314OriginalTernaryCover (Applies)
open Row314Exact29PhysicalSigns (caseAt)
def key (i : Nat) : Option Ticket := do
  let e ← Row314Common13EvenData.entry i
  if Usable e then some (clipped e i) else none

theorem resolve {id : Nat} {g : Ticket} (found : key id = some g) :
    ∃ e, Row314Common13EvenData.entry id = some e ∧ Usable e ∧ clipped e id = g := by
  cases h : Row314Common13EvenData.entry id with
  | none => simp [key,h] at found
  | some e =>
    by_cases use : Usable e
    · exact ⟨e,by simp [h],use,by simpa [key,h,use] using found⟩
    · simp [key,h,use] at found

/-- Recover the original mixed cofactor, including its first natural lift.
The selected physical sign fixes the binary phase and the tree fixes the trit. -/
theorem cofactor {id t : Nat} {g : Ticket} {j : Fin 104}
    (found : key id = some g) (phase : (caseAt j).1 = t%16) (covers : Applies g.grant j.val t) :
    ∃ e n, Row314Common13EvenData.entry id = some e ∧
      t = e.first+e.stride*n ∧ e.signs.testBit j.val = true := by
  obtain ⟨e,entry,use,rfl⟩ := resolve found
  have ok := Entry.facts (Row314Common13EvenData.entry_valid entry)
  obtain ⟨n,eqn,sign⟩ := lift_entry use ok.1 ok.2.1 phase covers
  exact ⟨e,n,entry,eqn,sign⟩

#print axioms cofactor
end CollatzConjecture.Row314Common13EvenPhase
