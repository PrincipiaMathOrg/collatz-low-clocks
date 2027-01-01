import Mathlib
import Collatz.Community.Ledger.CycleMinBound24a

/-! Cycle minima `≥ 2^24`: bin 28. -/

namespace CollatzConjecture.CycleMinBound24

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk
  CollatzConjecture.CycleMinBound

theorem k28 : ((surv 1024 12).filter fun r => gidx r % 29 = 28).all
    (fun r => (grow 1024 12 [r] 12).all okMin24) = true := by decide +kernel

end CollatzConjecture.CycleMinBound24
