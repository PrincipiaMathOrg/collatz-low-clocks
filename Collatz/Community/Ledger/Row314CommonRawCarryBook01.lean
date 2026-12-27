import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio001
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio002
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio003
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio004
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio005
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio006
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio007
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio008
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio009
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio010
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio011
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio012
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio013
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio014
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio015
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio016
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio017
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio018

namespace CollatzConjecture.Row314CommonRawCarryBook01
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

open Row314RegisteredCarryCharts (Chart check)

def pages : List (List Chart) := [Row314Raw24CarryPortfolio001.rows, Row314Raw24CarryPortfolio002.rows, Row314Raw24CarryPortfolio003.rows, Row314Raw24CarryPortfolio004.rows, Row314Raw24CarryPortfolio005.rows, Row314Raw24CarryPortfolio006.rows, Row314Raw24CarryPortfolio007.rows, Row314Raw24CarryPortfolio008.rows, Row314Raw24CarryPortfolio009.rows, Row314Raw24CarryPortfolio010.rows, Row314Raw24CarryPortfolio011.rows, Row314Raw24CarryPortfolio012.rows, Row314Raw24CarryPortfolio013.rows, Row314Raw24CarryPortfolio014.rows, Row314Raw24CarryPortfolio015.rows, Row314Raw24CarryPortfolio016.rows, Row314Raw24CarryPortfolio017.rows, Row314Raw24CarryPortfolio018.rows]

theorem checked (page : List Chart) (hp : page ∈ pages) : page.all check = true := by
  simp only [pages, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst page
    exact Row314Raw24CarryPortfolio001.verified
  · subst page
    exact Row314Raw24CarryPortfolio002.verified
  · subst page
    exact Row314Raw24CarryPortfolio003.verified
  · subst page
    exact Row314Raw24CarryPortfolio004.verified
  · subst page
    exact Row314Raw24CarryPortfolio005.verified
  · subst page
    exact Row314Raw24CarryPortfolio006.verified
  · subst page
    exact Row314Raw24CarryPortfolio007.verified
  · subst page
    exact Row314Raw24CarryPortfolio008.verified
  · subst page
    exact Row314Raw24CarryPortfolio009.verified
  · subst page
    exact Row314Raw24CarryPortfolio010.verified
  · subst page
    exact Row314Raw24CarryPortfolio011.verified
  · subst page
    exact Row314Raw24CarryPortfolio012.verified
  · subst page
    exact Row314Raw24CarryPortfolio013.verified
  · subst page
    exact Row314Raw24CarryPortfolio014.verified
  · subst page
    exact Row314Raw24CarryPortfolio015.verified
  · subst page
    exact Row314Raw24CarryPortfolio016.verified
  · subst page
    exact Row314Raw24CarryPortfolio017.verified
  · subst page
    exact Row314Raw24CarryPortfolio018.verified

def licensed (v : Nat) : Prop := Row314CommonRawOriginal.accepts pages (sourceIndex v) = true

theorem at_raw (v : Nat) (h : licensed v) : Paid (sourceIndex v) :=
  Row314CommonRawOriginal.paid_of_book pages checked _ h

end CollatzConjecture.Row314CommonRawCarryBook01
#print axioms CollatzConjecture.Row314CommonRawCarryBook01.checked
#print axioms CollatzConjecture.Row314CommonRawCarryBook01.at_raw
