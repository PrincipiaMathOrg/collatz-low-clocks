import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio109
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio110
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio111
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio112
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio113
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio114
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio115
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio116
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio117
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio118
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio119
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio120
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio121
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio122
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio123
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio124
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio125
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio126

namespace CollatzConjecture.Row314CommonRawCarryBook07
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

open Row314RegisteredCarryCharts (Chart check)

def pages : List (List Chart) := [Row314Raw24CarryPortfolio109.rows, Row314Raw24CarryPortfolio110.rows, Row314Raw24CarryPortfolio111.rows, Row314Raw24CarryPortfolio112.rows, Row314Raw24CarryPortfolio113.rows, Row314Raw24CarryPortfolio114.rows, Row314Raw24CarryPortfolio115.rows, Row314Raw24CarryPortfolio116.rows, Row314Raw24CarryPortfolio117.rows, Row314Raw24CarryPortfolio118.rows, Row314Raw24CarryPortfolio119.rows, Row314Raw24CarryPortfolio120.rows, Row314Raw24CarryPortfolio121.rows, Row314Raw24CarryPortfolio122.rows, Row314Raw24CarryPortfolio123.rows, Row314Raw24CarryPortfolio124.rows, Row314Raw24CarryPortfolio125.rows, Row314Raw24CarryPortfolio126.rows]

theorem checked (page : List Chart) (hp : page ∈ pages) : page.all check = true := by
  simp only [pages, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst page
    exact Row314Raw24CarryPortfolio109.verified
  · subst page
    exact Row314Raw24CarryPortfolio110.verified
  · subst page
    exact Row314Raw24CarryPortfolio111.verified
  · subst page
    exact Row314Raw24CarryPortfolio112.verified
  · subst page
    exact Row314Raw24CarryPortfolio113.verified
  · subst page
    exact Row314Raw24CarryPortfolio114.verified
  · subst page
    exact Row314Raw24CarryPortfolio115.verified
  · subst page
    exact Row314Raw24CarryPortfolio116.verified
  · subst page
    exact Row314Raw24CarryPortfolio117.verified
  · subst page
    exact Row314Raw24CarryPortfolio118.verified
  · subst page
    exact Row314Raw24CarryPortfolio119.verified
  · subst page
    exact Row314Raw24CarryPortfolio120.verified
  · subst page
    exact Row314Raw24CarryPortfolio121.verified
  · subst page
    exact Row314Raw24CarryPortfolio122.verified
  · subst page
    exact Row314Raw24CarryPortfolio123.verified
  · subst page
    exact Row314Raw24CarryPortfolio124.verified
  · subst page
    exact Row314Raw24CarryPortfolio125.verified
  · subst page
    exact Row314Raw24CarryPortfolio126.verified

def licensed (v : Nat) : Prop := Row314CommonRawOriginal.accepts pages (sourceIndex v) = true

theorem at_raw (v : Nat) (h : licensed v) : Paid (sourceIndex v) :=
  Row314CommonRawOriginal.paid_of_book pages checked _ h

end CollatzConjecture.Row314CommonRawCarryBook07
#print axioms CollatzConjecture.Row314CommonRawCarryBook07.checked
#print axioms CollatzConjecture.Row314CommonRawCarryBook07.at_raw
