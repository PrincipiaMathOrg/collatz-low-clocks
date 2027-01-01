import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio019
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio020
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio021
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio022
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio023
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio024
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio025
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio026
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio027
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio028
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio029
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio030
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio031
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio032
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio033
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio034
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio035
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio036

namespace CollatzConjecture.Row314CommonRawCarryBook02
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

open Row314RegisteredCarryCharts (Chart check)

def pages : List (List Chart) := [Row314Raw24CarryPortfolio019.rows, Row314Raw24CarryPortfolio020.rows, Row314Raw24CarryPortfolio021.rows, Row314Raw24CarryPortfolio022.rows, Row314Raw24CarryPortfolio023.rows, Row314Raw24CarryPortfolio024.rows, Row314Raw24CarryPortfolio025.rows, Row314Raw24CarryPortfolio026.rows, Row314Raw24CarryPortfolio027.rows, Row314Raw24CarryPortfolio028.rows, Row314Raw24CarryPortfolio029.rows, Row314Raw24CarryPortfolio030.rows, Row314Raw24CarryPortfolio031.rows, Row314Raw24CarryPortfolio032.rows, Row314Raw24CarryPortfolio033.rows, Row314Raw24CarryPortfolio034.rows, Row314Raw24CarryPortfolio035.rows, Row314Raw24CarryPortfolio036.rows]

theorem checked (page : List Chart) (hp : page ∈ pages) : page.all check = true := by
  simp only [pages, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst page
    exact Row314Raw24CarryPortfolio019.verified
  · subst page
    exact Row314Raw24CarryPortfolio020.verified
  · subst page
    exact Row314Raw24CarryPortfolio021.verified
  · subst page
    exact Row314Raw24CarryPortfolio022.verified
  · subst page
    exact Row314Raw24CarryPortfolio023.verified
  · subst page
    exact Row314Raw24CarryPortfolio024.verified
  · subst page
    exact Row314Raw24CarryPortfolio025.verified
  · subst page
    exact Row314Raw24CarryPortfolio026.verified
  · subst page
    exact Row314Raw24CarryPortfolio027.verified
  · subst page
    exact Row314Raw24CarryPortfolio028.verified
  · subst page
    exact Row314Raw24CarryPortfolio029.verified
  · subst page
    exact Row314Raw24CarryPortfolio030.verified
  · subst page
    exact Row314Raw24CarryPortfolio031.verified
  · subst page
    exact Row314Raw24CarryPortfolio032.verified
  · subst page
    exact Row314Raw24CarryPortfolio033.verified
  · subst page
    exact Row314Raw24CarryPortfolio034.verified
  · subst page
    exact Row314Raw24CarryPortfolio035.verified
  · subst page
    exact Row314Raw24CarryPortfolio036.verified

def licensed (v : Nat) : Prop := Row314CommonRawOriginal.accepts pages (sourceIndex v) = true

theorem at_raw (v : Nat) (h : licensed v) : Paid (sourceIndex v) :=
  Row314CommonRawOriginal.paid_of_book pages checked _ h

end CollatzConjecture.Row314CommonRawCarryBook02
#print axioms CollatzConjecture.Row314CommonRawCarryBook02.checked
#print axioms CollatzConjecture.Row314CommonRawCarryBook02.at_raw
