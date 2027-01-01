import Mathlib
import Collatz.Community.Ledger.FastPeriodChunk

/-! Chunks of the period-18 cycle certificate `check2 18`. -/

namespace CollatzConjecture.FastPeriod18a

open CollatzConjecture.FastPeriod CollatzConjecture.FastPeriodChunk

theorem c18_0 : (List.range' 0 32768).all (body 18) = true := by decide +kernel

theorem c18_1 : (List.range' 32768 32768).all (body 18) = true := by decide +kernel

end CollatzConjecture.FastPeriod18a
