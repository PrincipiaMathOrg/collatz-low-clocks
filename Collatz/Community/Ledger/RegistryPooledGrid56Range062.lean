import Collatz.Community.Ledger.RegistryPooledGrid56Core

namespace CollatzConjecture.RegistryPooledGrid56
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_062 : test 62=true := by decide +kernel
private theorem box_063 : test 63=true := by decide +kernel
private theorem box_064 : test 64=true := by decide +kernel
private theorem box_065 : test 65=true := by decide +kernel
private theorem box_066 : test 66=true := by decide +kernel
private theorem box_067 : test 67=true := by decide +kernel
private theorem box_068 : test 68=true := by decide +kernel
private theorem box_069 : test 69=true := by decide +kernel
private theorem box_070 : test 70=true := by decide +kernel
private theorem box_071 : test 71=true := by decide +kernel
private theorem box_072 : test 72=true := by decide +kernel

theorem range_062 (i : ℕ) (lo : 62 ≤ i) (hi : i < 73) : test i=true := by
  interval_cases i
  · exact box_062
  · exact box_063
  · exact box_064
  · exact box_065
  · exact box_066
  · exact box_067
  · exact box_068
  · exact box_069
  · exact box_070
  · exact box_071
  · exact box_072

end CollatzConjecture.RegistryPooledGrid56
