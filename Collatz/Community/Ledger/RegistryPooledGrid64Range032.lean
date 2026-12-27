import Collatz.Community.Ledger.RegistryPooledGrid64Core

namespace CollatzConjecture.RegistryPooledGrid64
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_032 : test 32=true := by decide +kernel
private theorem box_033 : test 33=true := by decide +kernel
private theorem box_034 : test 34=true := by decide +kernel
private theorem box_035 : test 35=true := by decide +kernel

theorem range_032 (i : ℕ) (lo : 32 ≤ i) (hi : i < 36) : test i=true := by
  interval_cases i
  · exact box_032
  · exact box_033
  · exact box_034
  · exact box_035

end CollatzConjecture.RegistryPooledGrid64
