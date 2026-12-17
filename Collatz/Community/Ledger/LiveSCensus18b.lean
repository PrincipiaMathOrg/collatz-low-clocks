import Collatz.Community.Ledger.LiveSCensus18

/-! Chunk certificates for `LiveSCensus18` (see that file). -/

namespace CollatzConjecture.LiveSCensus18

open TrancheCount

set_option maxHeartbeats 0 in
theorem c14_65536 : countK 262144 liveB 14 65536 = 2355 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14_81920 : countK 262144 liveB 14 81920 = 2373 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14_98304 : countK 262144 liveB 14 98304 = 2321 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14_114688 : countK 262144 liveB 14 114688 = 2041 := by decide +kernel


end CollatzConjecture.LiveSCensus18
