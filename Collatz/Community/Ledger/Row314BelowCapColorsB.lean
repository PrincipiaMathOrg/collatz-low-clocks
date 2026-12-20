import Collatz.Community.Ledger.Row314BelowCapColorDefs

/-! 5-coloring certificate, part B: classes 1 to 4 (Row314BelowCapFive). -/

namespace CollatzConjecture.Row314BelowCapFive

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem class1_ok : classCert 1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem class2_ok : classCert 2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem class3_ok : classCert 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem class4_ok : classCert 4 = true := by decide +kernel

#print axioms class1_ok
#print axioms class2_ok
#print axioms class3_ok
#print axioms class4_ok

end CollatzConjecture.Row314BelowCapFive
