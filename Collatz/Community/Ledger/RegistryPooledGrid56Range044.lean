import Collatz.Community.Ledger.RegistryPooledGrid56Core

namespace CollatzConjecture.RegistryPooledGrid56
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_044 : test 44=true := by decide +kernel
private theorem box_045 : test 45=true := by decide +kernel
private theorem box_046 : test 46=true := by decide +kernel
private theorem box_047 : test 47=true := by decide +kernel
private theorem box_048 : test 48=true := by decide +kernel
private theorem box_049 : test 49=true := by decide +kernel
private theorem box_050 : test 50=true := by decide +kernel
private theorem box_051 : test 51=true := by decide +kernel

theorem range_044 (i : ℕ) (lo : 44 ≤ i) (hi : i < 52) : test i=true := by
  interval_cases i
  · exact box_044
  · exact box_045
  · exact box_046
  · exact box_047
  · exact box_048
  · exact box_049
  · exact box_050
  · exact box_051

end CollatzConjecture.RegistryPooledGrid56
