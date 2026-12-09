import Collatz.Community.Ledger.TriplingIntervalChargedExcept
import Collatz.Community.Ledger.TriplingInitialInterval38

namespace CollatzConjecture.TriplingHistoricalChargeReplay
open TriplingDescentWords
open private part0 from Collatz.Community.Ledger.TriplingInitialInterval38

set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-- Direct rerun of the original 38-cover, at its original input and multiplier, with
the exempt-class checker. The three proposed residues are tested independently. -/
theorem original_tree :
    accepts (TriplingIntervalChargedExcept.checkS [(35184372088832,35184372088803)]) 38 part0 2 1=false ∧
    accepts (TriplingIntervalChargedExcept.checkS [(140737488355328,46912496118403)]) 38 part0 2 1=false ∧
    accepts (TriplingIntervalChargedExcept.checkS [(35184372088832,15637498706147)]) 38 part0 2 1=false := by
  decide +kernel

/-- Three concrete interval inputs and gate prices. Every gate is admitted; the
width-seven parent condition has the exact 3-adic admission, even if only admitted
parents in the target binary class receive the larger tariff. -/
theorem local_price_failures :
    let n5:=8796093022207
    let c5:=211106232532963
    let n7:=1876499844737547
    let c7:=469124961184387
    let nz:=1892137343443851
    let cz:=473034335860963
    c5%9=1 ∧ (c5+29)%2^45=0 ∧
    c7%9=1 ∧ (3*c7+119)%2^47=0 ∧
    cz%9=1 ∧ (9*cz+5)%2^45=0 ∧
    c5≤38*n5 ∧ 38*n5<1048576*c5 ∧ c7≤38*n7 ∧ 38*n7<1048576*c7 ∧
    cz≤38*nz ∧ 38*nz<1048576*cz := by decide +kernel

#print axioms original_tree
#print axioms local_price_failures
end CollatzConjecture.TriplingHistoricalChargeReplay
