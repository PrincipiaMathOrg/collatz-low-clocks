import Mathlib
import Collatz.Community.Ledger.FastSieveChunk

/-! Root chunks (`r % 7 = j`) of the sieved period-21 certificate. -/

namespace CollatzConjecture.FastSieve21b

open CollatzConjecture.FastPeriodChunk CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk

theorem c21_3 : ((surv 1024 10).filter fun r => r % 7 = 3).all
    (fun r => (grow 1024 10 [r] 11).all (body 21)) = true := by decide +kernel

theorem c21_4 : ((surv 1024 10).filter fun r => r % 7 = 4).all
    (fun r => (grow 1024 10 [r] 11).all (body 21)) = true := by decide +kernel

end CollatzConjecture.FastSieve21b
