import Mathlib
import Collatz.Community.Ledger.FastSieveChunk

/-! Root chunks (`r % 21 = j`) of the sieved period-23 certificate. -/

namespace CollatzConjecture.FastSieve23a

open CollatzConjecture.FastPeriodChunk CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk

theorem c23_0 : ((surv 1024 10).filter fun r => r % 21 = 0).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

theorem c23_1 : ((surv 1024 10).filter fun r => r % 21 = 1).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

theorem c23_2 : ((surv 1024 10).filter fun r => r % 21 = 2).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

theorem c23_3 : ((surv 1024 10).filter fun r => r % 21 = 3).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

theorem c23_4 : ((surv 1024 10).filter fun r => r % 21 = 4).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

end CollatzConjecture.FastSieve23a
