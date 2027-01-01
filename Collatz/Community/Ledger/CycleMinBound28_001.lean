import Mathlib
import Collatz.Community.Ledger.CycleMinBound28_000

/-! Cycle minima `≥ 2^28`: bin 1. -/

namespace CollatzConjecture.CycleMinBound28

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk
  CollatzConjecture.CycleMinBound

set_option maxHeartbeats 0 in
theorem k1 : ((surv 1024 14).filter fun r => gidx r % 256 = 1).all
    (fun r => (grow 1024 14 [r] 14).all okMin28) = true := by decide +kernel

end CollatzConjecture.CycleMinBound28
