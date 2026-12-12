import Collatz.Community.Ledger.RegistryPooledGrid64Core

namespace CollatzConjecture.RegistryPooledGrid64
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_071 : test 71=true := by decide +kernel
private theorem box_072 : test 72=true := by decide +kernel
private theorem box_073 : test 73=true := by decide +kernel
private theorem box_074 : test 74=true := by decide +kernel
private theorem box_075 : test 75=true := by decide +kernel
private theorem box_076 : test 76=true := by decide +kernel
private theorem box_077 : test 77=true := by decide +kernel
private theorem box_078 : test 78=true := by decide +kernel
private theorem box_079 : test 79=true := by decide +kernel
private theorem box_080 : test 80=true := by decide +kernel

theorem range_071 (i : ℕ) (lo : 71 ≤ i) (hi : i < 81) : test i=true := by
  interval_cases i
  · exact box_071
  · exact box_072
  · exact box_073
  · exact box_074
  · exact box_075
  · exact box_076
  · exact box_077
  · exact box_078
  · exact box_079
  · exact box_080

end CollatzConjecture.RegistryPooledGrid64
