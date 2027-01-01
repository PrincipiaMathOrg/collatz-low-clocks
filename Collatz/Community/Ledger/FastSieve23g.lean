import Mathlib
import Collatz.Community.Ledger.FastSieveChunk

/-! Root chunks (`r % 21 = j`) of the sieved period-23 certificate. -/

namespace CollatzConjecture.FastSieve23g

open CollatzConjecture.FastPeriodChunk CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk

theorem c23_16 : ((surv 1024 10).filter fun r => r % 21 = 16).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

theorem c23_17 : ((surv 1024 10).filter fun r => r % 21 = 17).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

theorem c23_18 : ((surv 1024 10).filter fun r => r % 21 = 18).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

end CollatzConjecture.FastSieve23g
