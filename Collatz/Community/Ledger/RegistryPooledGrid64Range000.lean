import Collatz.Community.Ledger.RegistryPooledGrid64Core

namespace CollatzConjecture.RegistryPooledGrid64
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_001 : test 1=true := by decide +kernel
private theorem box_002 : test 2=true := by decide +kernel
private theorem box_003 : test 3=true := by decide +kernel
private theorem box_004 : test 4=true := by decide +kernel

theorem range_000 (i : ℕ) (lo : 0 ≤ i) (hi : i < 5) : test i=true := by
  interval_cases i
  · exact first_row
  · exact box_001
  · exact box_002
  · exact box_003
  · exact box_004

end CollatzConjecture.RegistryPooledGrid64
