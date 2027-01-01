import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio091
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio092
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio093
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio094
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio095
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio096
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio097
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio098
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio099
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio100
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio101
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio102
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio103
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio104
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio105
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio106
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio107
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio108

namespace CollatzConjecture.Row314CommonRawCarryBook06
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

open Row314RegisteredCarryCharts (Chart check)

def pages : List (List Chart) := [Row314Raw24CarryPortfolio091.rows, Row314Raw24CarryPortfolio092.rows, Row314Raw24CarryPortfolio093.rows, Row314Raw24CarryPortfolio094.rows, Row314Raw24CarryPortfolio095.rows, Row314Raw24CarryPortfolio096.rows, Row314Raw24CarryPortfolio097.rows, Row314Raw24CarryPortfolio098.rows, Row314Raw24CarryPortfolio099.rows, Row314Raw24CarryPortfolio100.rows, Row314Raw24CarryPortfolio101.rows, Row314Raw24CarryPortfolio102.rows, Row314Raw24CarryPortfolio103.rows, Row314Raw24CarryPortfolio104.rows, Row314Raw24CarryPortfolio105.rows, Row314Raw24CarryPortfolio106.rows, Row314Raw24CarryPortfolio107.rows, Row314Raw24CarryPortfolio108.rows]

theorem checked (page : List Chart) (hp : page ∈ pages) : page.all check = true := by
  simp only [pages, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst page
    exact Row314Raw24CarryPortfolio091.verified
  · subst page
    exact Row314Raw24CarryPortfolio092.verified
  · subst page
    exact Row314Raw24CarryPortfolio093.verified
  · subst page
    exact Row314Raw24CarryPortfolio094.verified
  · subst page
    exact Row314Raw24CarryPortfolio095.verified
  · subst page
    exact Row314Raw24CarryPortfolio096.verified
  · subst page
    exact Row314Raw24CarryPortfolio097.verified
  · subst page
    exact Row314Raw24CarryPortfolio098.verified
  · subst page
    exact Row314Raw24CarryPortfolio099.verified
  · subst page
    exact Row314Raw24CarryPortfolio100.verified
  · subst page
    exact Row314Raw24CarryPortfolio101.verified
  · subst page
    exact Row314Raw24CarryPortfolio102.verified
  · subst page
    exact Row314Raw24CarryPortfolio103.verified
  · subst page
    exact Row314Raw24CarryPortfolio104.verified
  · subst page
    exact Row314Raw24CarryPortfolio105.verified
  · subst page
    exact Row314Raw24CarryPortfolio106.verified
  · subst page
    exact Row314Raw24CarryPortfolio107.verified
  · subst page
    exact Row314Raw24CarryPortfolio108.verified

def licensed (v : Nat) : Prop := Row314CommonRawOriginal.accepts pages (sourceIndex v) = true

theorem at_raw (v : Nat) (h : licensed v) : Paid (sourceIndex v) :=
  Row314CommonRawOriginal.paid_of_book pages checked _ h

end CollatzConjecture.Row314CommonRawCarryBook06
#print axioms CollatzConjecture.Row314CommonRawCarryBook06.checked
#print axioms CollatzConjecture.Row314CommonRawCarryBook06.at_raw
