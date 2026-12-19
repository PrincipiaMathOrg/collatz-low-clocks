import Collatz.Community.Ledger.RegistryPooledGrid56Core

namespace CollatzConjecture.RegistryPooledGrid56
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_036 : test 36=true := by decide +kernel
private theorem box_037 : test 37=true := by decide +kernel
private theorem box_038 : test 38=true := by decide +kernel
private theorem box_039 : test 39=true := by decide +kernel
private theorem box_040 : test 40=true := by decide +kernel
private theorem box_041 : test 41=true := by decide +kernel
private theorem box_042 : test 42=true := by decide +kernel
private theorem box_043 : test 43=true := by decide +kernel

theorem range_036 (i : ℕ) (lo : 36 ≤ i) (hi : i < 44) : test i=true := by
  interval_cases i
  · exact box_036
  · exact box_037
  · exact box_038
  · exact box_039
  · exact box_040
  · exact box_041
  · exact box_042
  · exact box_043

end CollatzConjecture.RegistryPooledGrid56
