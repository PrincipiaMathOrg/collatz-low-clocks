import Mathlib
import Collatz.Community.Ledger.FastPeriodChunk

/-! Chunks of the period-18 cycle certificate `check2 18`. -/

namespace CollatzConjecture.FastPeriod18b

open CollatzConjecture.FastPeriod CollatzConjecture.FastPeriodChunk

theorem c18_2 : (List.range' 65536 32768).all (body 18) = true := by decide +kernel

theorem c18_3 : (List.range' 98304 32768).all (body 18) = true := by decide +kernel

end CollatzConjecture.FastPeriod18b
