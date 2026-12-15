import Collatz.Community.Ledger.RegistryPooledGrid64Core

namespace CollatzConjecture.RegistryPooledGrid64
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_041 : test 41=true := by decide +kernel
private theorem box_042 : test 42=true := by decide +kernel
private theorem box_043 : test 43=true := by decide +kernel
private theorem box_044 : test 44=true := by decide +kernel
private theorem box_045 : test 45=true := by decide +kernel
private theorem box_046 : test 46=true := by decide +kernel

theorem range_041 (i : ℕ) (lo : 41 ≤ i) (hi : i < 47) : test i=true := by
  interval_cases i
  · exact box_041
  · exact box_042
  · exact box_043
  · exact box_044
  · exact box_045
  · exact box_046

end CollatzConjecture.RegistryPooledGrid64
