import Mathlib
import Collatz.Community.Ledger.FastSieveChunk

/-! Root chunks (`r % 21 = j`) of the sieved period-23 certificate. -/

namespace CollatzConjecture.FastSieve23c

open CollatzConjecture.FastPeriodChunk CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk

theorem c23_7 : ((surv 1024 10).filter fun r => r % 21 = 7).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

theorem c23_8 : ((surv 1024 10).filter fun r => r % 21 = 8).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

end CollatzConjecture.FastSieve23c
