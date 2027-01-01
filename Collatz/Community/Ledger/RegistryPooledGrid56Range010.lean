import Collatz.Community.Ledger.RegistryPooledGrid56Core

namespace CollatzConjecture.RegistryPooledGrid56
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_010 : test 10=true := by decide +kernel
private theorem box_011 : test 11=true := by decide +kernel
private theorem box_012 : test 12=true := by decide +kernel
private theorem box_013 : test 13=true := by decide +kernel

theorem range_010 (i : ℕ) (lo : 10 ≤ i) (hi : i < 14) : test i=true := by
  interval_cases i
  · exact box_010
  · exact box_011
  · exact box_012
  · exact box_013

end CollatzConjecture.RegistryPooledGrid56
