import Mathlib
import Collatz.Community.Ledger.CycleMinBound27_000

/-! Cycle minima `≥ 2^27`: bin 88. -/

namespace CollatzConjecture.CycleMinBound27

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk
  CollatzConjecture.CycleMinBound

set_option maxHeartbeats 0 in
theorem k88 : ((surv 1024 14).filter fun r => gidx r % 110 = 88).all
    (fun r => (grow 1024 14 [r] 13).all okMin27) = true := by decide +kernel

end CollatzConjecture.CycleMinBound27
