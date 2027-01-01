import Mathlib
import Collatz.Community.Ledger.FastSieveChunk

/-! Root chunks (`r % 7 = j`) of the sieved period-22 certificate. -/

namespace CollatzConjecture.FastSieve22a

open CollatzConjecture.FastPeriodChunk CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk

theorem c22_0 : ((surv 1024 10).filter fun r => r % 7 = 0).all
    (fun r => (grow 1024 10 [r] 12).all (body 22)) = true := by decide +kernel

theorem c22_1 : ((surv 1024 10).filter fun r => r % 7 = 1).all
    (fun r => (grow 1024 10 [r] 12).all (body 22)) = true := by decide +kernel

end CollatzConjecture.FastSieve22a
