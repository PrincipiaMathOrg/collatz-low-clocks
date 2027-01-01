import Collatz.Community.Ledger.LiveSCensus18

/-! Chunk certificates for `LiveSCensus18` (see that file). -/

namespace CollatzConjecture.LiveSCensus18

open TrancheCount

set_option maxHeartbeats 0 in
theorem c14_131072 : countK 262144 liveB 14 131072 = 1991 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14_147456 : countK 262144 liveB 14 147456 = 2005 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14_163840 : countK 262144 liveB 14 163840 = 1990 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14_180224 : countK 262144 liveB 14 180224 = 1963 := by decide +kernel


end CollatzConjecture.LiveSCensus18
