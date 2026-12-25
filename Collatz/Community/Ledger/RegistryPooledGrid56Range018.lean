import Collatz.Community.Ledger.RegistryPooledGrid56Core

namespace CollatzConjecture.RegistryPooledGrid56
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

private theorem box_018 : test 18=true := by decide +kernel
private theorem box_019 : test 19=true := by decide +kernel
private theorem box_020 : test 20=true := by decide +kernel
private theorem box_021 : test 21=true := by decide +kernel
private theorem box_022 : test 22=true := by decide +kernel
private theorem box_023 : test 23=true := by decide +kernel

theorem range_018 (i : ℕ) (lo : 18 ≤ i) (hi : i < 24) : test i=true := by
  interval_cases i
  · exact box_018
  · exact box_019
  · exact box_020
  · exact box_021
  · exact box_022
  · exact box_023

end CollatzConjecture.RegistryPooledGrid56
