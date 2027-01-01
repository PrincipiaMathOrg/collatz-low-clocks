import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio037
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio038
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio039
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio040
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio041
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio042
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio043
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio044
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio045
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio046
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio047
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio048
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio049
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio050
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio051
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio052
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio053
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio054

namespace CollatzConjecture.Row314CommonRawCarryBook03
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

open Row314RegisteredCarryCharts (Chart check)

def pages : List (List Chart) := [Row314Raw24CarryPortfolio037.rows, Row314Raw24CarryPortfolio038.rows, Row314Raw24CarryPortfolio039.rows, Row314Raw24CarryPortfolio040.rows, Row314Raw24CarryPortfolio041.rows, Row314Raw24CarryPortfolio042.rows, Row314Raw24CarryPortfolio043.rows, Row314Raw24CarryPortfolio044.rows, Row314Raw24CarryPortfolio045.rows, Row314Raw24CarryPortfolio046.rows, Row314Raw24CarryPortfolio047.rows, Row314Raw24CarryPortfolio048.rows, Row314Raw24CarryPortfolio049.rows, Row314Raw24CarryPortfolio050.rows, Row314Raw24CarryPortfolio051.rows, Row314Raw24CarryPortfolio052.rows, Row314Raw24CarryPortfolio053.rows, Row314Raw24CarryPortfolio054.rows]

theorem checked (page : List Chart) (hp : page ∈ pages) : page.all check = true := by
  simp only [pages, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst page
    exact Row314Raw24CarryPortfolio037.verified
  · subst page
    exact Row314Raw24CarryPortfolio038.verified
  · subst page
    exact Row314Raw24CarryPortfolio039.verified
  · subst page
    exact Row314Raw24CarryPortfolio040.verified
  · subst page
    exact Row314Raw24CarryPortfolio041.verified
  · subst page
    exact Row314Raw24CarryPortfolio042.verified
  · subst page
    exact Row314Raw24CarryPortfolio043.verified
  · subst page
    exact Row314Raw24CarryPortfolio044.verified
  · subst page
    exact Row314Raw24CarryPortfolio045.verified
  · subst page
    exact Row314Raw24CarryPortfolio046.verified
  · subst page
    exact Row314Raw24CarryPortfolio047.verified
  · subst page
    exact Row314Raw24CarryPortfolio048.verified
  · subst page
    exact Row314Raw24CarryPortfolio049.verified
  · subst page
    exact Row314Raw24CarryPortfolio050.verified
  · subst page
    exact Row314Raw24CarryPortfolio051.verified
  · subst page
    exact Row314Raw24CarryPortfolio052.verified
  · subst page
    exact Row314Raw24CarryPortfolio053.verified
  · subst page
    exact Row314Raw24CarryPortfolio054.verified

def licensed (v : Nat) : Prop := Row314CommonRawOriginal.accepts pages (sourceIndex v) = true

theorem at_raw (v : Nat) (h : licensed v) : Paid (sourceIndex v) :=
  Row314CommonRawOriginal.paid_of_book pages checked _ h

end CollatzConjecture.Row314CommonRawCarryBook03
#print axioms CollatzConjecture.Row314CommonRawCarryBook03.checked
#print axioms CollatzConjecture.Row314CommonRawCarryBook03.at_raw
