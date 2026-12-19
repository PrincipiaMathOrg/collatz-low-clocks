import Collatz.Community.Ledger.RegistryPooledGrid56Core

namespace CollatzConjecture.RegistryPooledGrid56
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_052 : test 52=true := by decide +kernel
private theorem box_053 : test 53=true := by decide +kernel
private theorem box_054 : test 54=true := by decide +kernel
private theorem box_055 : test 55=true := by decide +kernel
private theorem box_056 : test 56=true := by decide +kernel
private theorem box_057 : test 57=true := by decide +kernel
private theorem box_058 : test 58=true := by decide +kernel
private theorem box_059 : test 59=true := by decide +kernel
private theorem box_060 : test 60=true := by decide +kernel
private theorem box_061 : test 61=true := by decide +kernel

theorem range_052 (i : ℕ) (lo : 52 ≤ i) (hi : i < 62) : test i=true := by
  interval_cases i
  · exact box_052
  · exact box_053
  · exact box_054
  · exact box_055
  · exact box_056
  · exact box_057
  · exact box_058
  · exact box_059
  · exact box_060
  · exact box_061

end CollatzConjecture.RegistryPooledGrid56
