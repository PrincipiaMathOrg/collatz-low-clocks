import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio073
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio074
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio075
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio076
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio077
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio078
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio079
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio080
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio081
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio082
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio083
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio084
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio085
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio086
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio087
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio088
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio089
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio090

namespace CollatzConjecture.Row314CommonRawCarryBook05
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

open Row314RegisteredCarryCharts (Chart check)

def pages : List (List Chart) := [Row314Raw24CarryPortfolio073.rows, Row314Raw24CarryPortfolio074.rows, Row314Raw24CarryPortfolio075.rows, Row314Raw24CarryPortfolio076.rows, Row314Raw24CarryPortfolio077.rows, Row314Raw24CarryPortfolio078.rows, Row314Raw24CarryPortfolio079.rows, Row314Raw24CarryPortfolio080.rows, Row314Raw24CarryPortfolio081.rows, Row314Raw24CarryPortfolio082.rows, Row314Raw24CarryPortfolio083.rows, Row314Raw24CarryPortfolio084.rows, Row314Raw24CarryPortfolio085.rows, Row314Raw24CarryPortfolio086.rows, Row314Raw24CarryPortfolio087.rows, Row314Raw24CarryPortfolio088.rows, Row314Raw24CarryPortfolio089.rows, Row314Raw24CarryPortfolio090.rows]

theorem checked (page : List Chart) (hp : page ∈ pages) : page.all check = true := by
  simp only [pages, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst page
    exact Row314Raw24CarryPortfolio073.verified
  · subst page
    exact Row314Raw24CarryPortfolio074.verified
  · subst page
    exact Row314Raw24CarryPortfolio075.verified
  · subst page
    exact Row314Raw24CarryPortfolio076.verified
  · subst page
    exact Row314Raw24CarryPortfolio077.verified
  · subst page
    exact Row314Raw24CarryPortfolio078.verified
  · subst page
    exact Row314Raw24CarryPortfolio079.verified
  · subst page
    exact Row314Raw24CarryPortfolio080.verified
  · subst page
    exact Row314Raw24CarryPortfolio081.verified
  · subst page
    exact Row314Raw24CarryPortfolio082.verified
  · subst page
    exact Row314Raw24CarryPortfolio083.verified
  · subst page
    exact Row314Raw24CarryPortfolio084.verified
  · subst page
    exact Row314Raw24CarryPortfolio085.verified
  · subst page
    exact Row314Raw24CarryPortfolio086.verified
  · subst page
    exact Row314Raw24CarryPortfolio087.verified
  · subst page
    exact Row314Raw24CarryPortfolio088.verified
  · subst page
    exact Row314Raw24CarryPortfolio089.verified
  · subst page
    exact Row314Raw24CarryPortfolio090.verified

def licensed (v : Nat) : Prop := Row314CommonRawOriginal.accepts pages (sourceIndex v) = true

theorem at_raw (v : Nat) (h : licensed v) : Paid (sourceIndex v) :=
  Row314CommonRawOriginal.paid_of_book pages checked _ h

end CollatzConjecture.Row314CommonRawCarryBook05
#print axioms CollatzConjecture.Row314CommonRawCarryBook05.checked
#print axioms CollatzConjecture.Row314CommonRawCarryBook05.at_raw
