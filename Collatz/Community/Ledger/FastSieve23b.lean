import Mathlib
import Collatz.Community.Ledger.FastSieveChunk

/-! Root chunks (`r % 21 = j`) of the sieved period-23 certificate. -/

namespace CollatzConjecture.FastSieve23b

open CollatzConjecture.FastPeriodChunk CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk

theorem c23_5 : ((surv 1024 10).filter fun r => r % 21 = 5).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

theorem c23_6 : ((surv 1024 10).filter fun r => r % 21 = 6).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

end CollatzConjecture.FastSieve23b
