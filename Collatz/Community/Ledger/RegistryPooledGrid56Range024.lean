import Collatz.Community.Ledger.RegistryPooledGrid56Core

namespace CollatzConjecture.RegistryPooledGrid56
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_024 : test 24=true := by decide +kernel
private theorem box_025 : test 25=true := by decide +kernel
private theorem box_026 : test 26=true := by decide +kernel
private theorem box_027 : test 27=true := by decide +kernel
private theorem box_028 : test 28=true := by decide +kernel
private theorem box_029 : test 29=true := by decide +kernel

theorem range_024 (i : ℕ) (lo : 24 ≤ i) (hi : i < 30) : test i=true := by
  interval_cases i
  · exact box_024
  · exact box_025
  · exact box_026
  · exact box_027
  · exact box_028
  · exact box_029

end CollatzConjecture.RegistryPooledGrid56
