import Collatz.Ledger.MixedResiduesMore

namespace MeetingClocks

open CollatzConjecture

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem clock_36713 :
    shortcutStep^[80] 5286682 = 20 ∧ shortcutStep^[408] 47580137 = 20 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem clock_40723 :
    shortcutStep^[92] 5864122 = 11 ∧ shortcutStep^[409] 52777097 = 11 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem clock_52898 :
    shortcutStep^[52] 7617322 = 20 ∧ shortcutStep^[388] 68555897 = 20 := by
  decide

#print axioms clock_36713
#print axioms clock_40723
#print axioms clock_52898

end MeetingClocks
