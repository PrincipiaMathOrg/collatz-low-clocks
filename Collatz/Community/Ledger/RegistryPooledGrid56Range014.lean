import Collatz.Community.Ledger.RegistryPooledGrid56Core

namespace CollatzConjecture.RegistryPooledGrid56
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_014 : test 14=true := by decide +kernel
private theorem box_015 : test 15=true := by decide +kernel
private theorem box_016 : test 16=true := by decide +kernel
private theorem box_017 : test 17=true := by decide +kernel

theorem range_014 (i : ℕ) (lo : 14 ≤ i) (hi : i < 18) : test i=true := by
  interval_cases i
  · exact box_014
  · exact box_015
  · exact box_016
  · exact box_017

end CollatzConjecture.RegistryPooledGrid56
