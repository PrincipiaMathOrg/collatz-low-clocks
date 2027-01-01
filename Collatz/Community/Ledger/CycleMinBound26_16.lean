import Mathlib
import Collatz.Community.Ledger.CycleMinBound26_00

/-! Cycle minima `≥ 2^26`: bin 16. -/

namespace CollatzConjecture.CycleMinBound26

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk
  CollatzConjecture.CycleMinBound

theorem k16 : ((surv 1024 14).filter fun r => gidx r % 66 = 16).all
    (fun r => (grow 1024 14 [r] 12).all okMin26) = true := by decide +kernel

end CollatzConjecture.CycleMinBound26
