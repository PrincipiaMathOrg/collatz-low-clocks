import Mathlib
import Collatz.Community.Ledger.CycleMinBound22a

/-! Cycle minima `≥ 2^22`: chunk(s) [4] mod 17. -/

namespace CollatzConjecture.CycleMinBound22

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk
  CollatzConjecture.CycleMinBound

theorem k4 : ((surv 1024 10).filter fun r => r % 17 = 4).all
    (fun r => (grow 1024 10 [r] 12).all okMin22) = true := by decide +kernel


end CollatzConjecture.CycleMinBound22
