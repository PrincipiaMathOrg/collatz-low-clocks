import Collatz.Community.Ledger.RegistryPooledGrid64Core

namespace CollatzConjecture.RegistryPooledGrid64
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_028 : test 28=true := by decide +kernel
private theorem box_029 : test 29=true := by decide +kernel
private theorem box_030 : test 30=true := by decide +kernel
private theorem box_031 : test 31=true := by decide +kernel

theorem range_028 (i : ℕ) (lo : 28 ≤ i) (hi : i < 32) : test i=true := by
  interval_cases i
  · exact box_028
  · exact box_029
  · exact box_030
  · exact box_031

end CollatzConjecture.RegistryPooledGrid64
