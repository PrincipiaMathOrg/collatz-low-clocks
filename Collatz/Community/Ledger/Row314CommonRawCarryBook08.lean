import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio127
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio128
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio129
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio130
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio131
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio132
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio133
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio134
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio135
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio136

namespace CollatzConjecture.Row314CommonRawCarryBook08
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

open Row314RegisteredCarryCharts (Chart check)

def pages : List (List Chart) := [Row314Raw24CarryPortfolio127.rows, Row314Raw24CarryPortfolio128.rows, Row314Raw24CarryPortfolio129.rows, Row314Raw24CarryPortfolio130.rows, Row314Raw24CarryPortfolio131.rows, Row314Raw24CarryPortfolio132.rows, Row314Raw24CarryPortfolio133.rows, Row314Raw24CarryPortfolio134.rows, Row314Raw24CarryPortfolio135.rows, Row314Raw24CarryPortfolio136.rows]

theorem checked (page : List Chart) (hp : page ∈ pages) : page.all check = true := by
  simp only [pages, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h
  · subst page
    exact Row314Raw24CarryPortfolio127.verified
  · subst page
    exact Row314Raw24CarryPortfolio128.verified
  · subst page
    exact Row314Raw24CarryPortfolio129.verified
  · subst page
    exact Row314Raw24CarryPortfolio130.verified
  · subst page
    exact Row314Raw24CarryPortfolio131.verified
  · subst page
    exact Row314Raw24CarryPortfolio132.verified
  · subst page
    exact Row314Raw24CarryPortfolio133.verified
  · subst page
    exact Row314Raw24CarryPortfolio134.verified
  · subst page
    exact Row314Raw24CarryPortfolio135.verified
  · subst page
    exact Row314Raw24CarryPortfolio136.verified

def licensed (v : Nat) : Prop := Row314CommonRawOriginal.accepts pages (sourceIndex v) = true

theorem at_raw (v : Nat) (h : licensed v) : Paid (sourceIndex v) :=
  Row314CommonRawOriginal.paid_of_book pages checked _ h

end CollatzConjecture.Row314CommonRawCarryBook08
#print axioms CollatzConjecture.Row314CommonRawCarryBook08.checked
#print axioms CollatzConjecture.Row314CommonRawCarryBook08.at_raw
