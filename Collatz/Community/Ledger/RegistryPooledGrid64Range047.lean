import Collatz.Community.Ledger.RegistryPooledGrid64Core

namespace CollatzConjecture.RegistryPooledGrid64
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_047 : test 47=true := by decide +kernel
private theorem box_048 : test 48=true := by decide +kernel
private theorem box_049 : test 49=true := by decide +kernel
private theorem box_050 : test 50=true := by decide +kernel
private theorem box_051 : test 51=true := by decide +kernel
private theorem box_052 : test 52=true := by decide +kernel

theorem range_047 (i : ℕ) (lo : 47 ≤ i) (hi : i < 53) : test i=true := by
  interval_cases i
  · exact box_047
  · exact box_048
  · exact box_049
  · exact box_050
  · exact box_051
  · exact box_052

end CollatzConjecture.RegistryPooledGrid64
