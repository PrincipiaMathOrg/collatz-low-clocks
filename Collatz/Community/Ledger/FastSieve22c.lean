import Mathlib
import Collatz.Community.Ledger.FastSieveChunk

/-! Root chunks (`r % 7 = j`) of the sieved period-22 certificate. -/

namespace CollatzConjecture.FastSieve22c

open CollatzConjecture.FastPeriodChunk CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk

theorem c22_4 : ((surv 1024 10).filter fun r => r % 7 = 4).all
    (fun r => (grow 1024 10 [r] 12).all (body 22)) = true := by decide +kernel

theorem c22_5 : ((surv 1024 10).filter fun r => r % 7 = 5).all
    (fun r => (grow 1024 10 [r] 12).all (body 22)) = true := by decide +kernel

end CollatzConjecture.FastSieve22c
