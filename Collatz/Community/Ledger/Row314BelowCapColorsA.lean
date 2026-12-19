import Collatz.Community.Ledger.Row314BelowCapColorDefs

/-! 5-coloring certificate, part A: slopes/colors and class 0 (Row314BelowCapFive). -/

namespace CollatzConjecture.Row314BelowCapFive

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem itemsCert_ok : itemsCert = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem class0_ok : classCert 0 = true := by decide +kernel

#print axioms itemsCert_ok
#print axioms class0_ok

end CollatzConjecture.Row314BelowCapFive
