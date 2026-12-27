import Collatz.Community.Ledger.RegistryPooledGrid64Core

namespace CollatzConjecture.RegistryPooledGrid64
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_023 : test 23=true := by decide +kernel
private theorem box_024 : test 24=true := by decide +kernel
private theorem box_025 : test 25=true := by decide +kernel
private theorem box_026 : test 26=true := by decide +kernel
private theorem box_027 : test 27=true := by decide +kernel

theorem range_023 (i : ℕ) (lo : 23 ≤ i) (hi : i < 28) : test i=true := by
  interval_cases i
  · exact box_023
  · exact box_024
  · exact box_025
  · exact box_026
  · exact box_027

end CollatzConjecture.RegistryPooledGrid64
