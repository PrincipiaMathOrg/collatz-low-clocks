import Mathlib
import Collatz.Community.Ledger.CycleMinBound22a

/-! Cycle minima `≥ 2^22`: chunk(s) [5, 0] mod 17. -/

namespace CollatzConjecture.CycleMinBound22

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk
  CollatzConjecture.CycleMinBound

theorem k5 : ((surv 1024 10).filter fun r => r % 17 = 5).all
    (fun r => (grow 1024 10 [r] 12).all okMin22) = true := by decide +kernel

theorem k0 : ((surv 1024 10).filter fun r => r % 17 = 0).all
    (fun r => (grow 1024 10 [r] 12).all okMin22) = true := by decide +kernel


end CollatzConjecture.CycleMinBound22
