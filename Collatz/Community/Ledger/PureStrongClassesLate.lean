import Collatz.Community.Ledger.PureStrongClasses
import Collatz.Community.Ledger.PureStrongReceipt511
import Collatz.Community.Ledger.PureStrongReceipt1024

/-!
# The t = 511 and t = 1024 strong receipts buy new whole classes

Instances of `PureStrongClasses.fresh`: each base lies in the strong removal of
`PureStrongClasses.criterion` and in neither earlier removal.
-/

namespace CollatzConjecture.PureStrongClassesLate
open MixedLateSquare PureStrongClasses

theorem new511 :
    let h:=max (8*12444+exponent 511) (8*481+exponent 511)
    strong (index 511 h 0) ∧ ¬HeightThreeResidualRank.covered (index 511 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 511 h 0) :=
  fresh PureStrongReceipt511.rec511 (by omega) (le_max_of_le_left (by omega))

theorem new1024 :
    let h:=max (8*24104+exponent 1024) (8*667+exponent 1024)
    strong (index 1024 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1024 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1024 h 0) :=
  fresh PureStrongReceipt1024.rec1024 (by omega) (le_max_of_le_left (by omega))

#print axioms new511
#print axioms new1024
end CollatzConjecture.PureStrongClassesLate
