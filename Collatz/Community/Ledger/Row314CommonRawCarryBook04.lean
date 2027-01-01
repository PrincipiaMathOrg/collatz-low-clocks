import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio055
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio056
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio057
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio058
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio059
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio060
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio061
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio062
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio063
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio064
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio065
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio066
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio067
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio068
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio069
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio070
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio071
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio072

namespace CollatzConjecture.Row314CommonRawCarryBook04
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

open Row314RegisteredCarryCharts (Chart check)

def pages : List (List Chart) := [Row314Raw24CarryPortfolio055.rows, Row314Raw24CarryPortfolio056.rows, Row314Raw24CarryPortfolio057.rows, Row314Raw24CarryPortfolio058.rows, Row314Raw24CarryPortfolio059.rows, Row314Raw24CarryPortfolio060.rows, Row314Raw24CarryPortfolio061.rows, Row314Raw24CarryPortfolio062.rows, Row314Raw24CarryPortfolio063.rows, Row314Raw24CarryPortfolio064.rows, Row314Raw24CarryPortfolio065.rows, Row314Raw24CarryPortfolio066.rows, Row314Raw24CarryPortfolio067.rows, Row314Raw24CarryPortfolio068.rows, Row314Raw24CarryPortfolio069.rows, Row314Raw24CarryPortfolio070.rows, Row314Raw24CarryPortfolio071.rows, Row314Raw24CarryPortfolio072.rows]

theorem checked (page : List Chart) (hp : page ∈ pages) : page.all check = true := by
  simp only [pages, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst page
    exact Row314Raw24CarryPortfolio055.verified
  · subst page
    exact Row314Raw24CarryPortfolio056.verified
  · subst page
    exact Row314Raw24CarryPortfolio057.verified
  · subst page
    exact Row314Raw24CarryPortfolio058.verified
  · subst page
    exact Row314Raw24CarryPortfolio059.verified
  · subst page
    exact Row314Raw24CarryPortfolio060.verified
  · subst page
    exact Row314Raw24CarryPortfolio061.verified
  · subst page
    exact Row314Raw24CarryPortfolio062.verified
  · subst page
    exact Row314Raw24CarryPortfolio063.verified
  · subst page
    exact Row314Raw24CarryPortfolio064.verified
  · subst page
    exact Row314Raw24CarryPortfolio065.verified
  · subst page
    exact Row314Raw24CarryPortfolio066.verified
  · subst page
    exact Row314Raw24CarryPortfolio067.verified
  · subst page
    exact Row314Raw24CarryPortfolio068.verified
  · subst page
    exact Row314Raw24CarryPortfolio069.verified
  · subst page
    exact Row314Raw24CarryPortfolio070.verified
  · subst page
    exact Row314Raw24CarryPortfolio071.verified
  · subst page
    exact Row314Raw24CarryPortfolio072.verified

def licensed (v : Nat) : Prop := Row314CommonRawOriginal.accepts pages (sourceIndex v) = true

theorem at_raw (v : Nat) (h : licensed v) : Paid (sourceIndex v) :=
  Row314CommonRawOriginal.paid_of_book pages checked _ h

end CollatzConjecture.Row314CommonRawCarryBook04
#print axioms CollatzConjecture.Row314CommonRawCarryBook04.checked
#print axioms CollatzConjecture.Row314CommonRawCarryBook04.at_raw
