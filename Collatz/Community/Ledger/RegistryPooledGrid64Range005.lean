import Collatz.Community.Ledger.RegistryPooledGrid64Core

namespace CollatzConjecture.RegistryPooledGrid64
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_005 : test 5=true := by decide +kernel
private theorem box_006 : test 6=true := by decide +kernel
private theorem box_007 : test 7=true := by decide +kernel
private theorem box_008 : test 8=true := by decide +kernel
private theorem box_009 : test 9=true := by decide +kernel

theorem range_005 (i : ℕ) (lo : 5 ≤ i) (hi : i < 10) : test i=true := by
  interval_cases i
  · exact box_005
  · exact box_006
  · exact box_007
  · exact box_008
  · exact box_009

end CollatzConjecture.RegistryPooledGrid64
