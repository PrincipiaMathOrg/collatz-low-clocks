import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw24ShallowPortfolio
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio000

namespace CollatzConjecture.Row314CommonRawCarryBook00
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

open Row314RegisteredCarryCharts (Chart check)

def pages : List (List Chart) := [Row314Raw24ShallowPortfolio.rows, Row314Raw24CarryPortfolio000.rows]

theorem checked (page : List Chart) (hp : page ∈ pages) : page.all check = true := by
  simp only [pages, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h
  · subst page
    exact Row314Raw24ShallowPortfolio.verified
  · subst page
    exact Row314Raw24CarryPortfolio000.verified

def licensed (v : Nat) : Prop := Row314CommonRawOriginal.accepts pages (sourceIndex v) = true

theorem at_raw (v : Nat) (h : licensed v) : Paid (sourceIndex v) :=
  Row314CommonRawOriginal.paid_of_book pages checked _ h

end CollatzConjecture.Row314CommonRawCarryBook00
#print axioms CollatzConjecture.Row314CommonRawCarryBook00.checked
#print axioms CollatzConjecture.Row314CommonRawCarryBook00.at_raw
