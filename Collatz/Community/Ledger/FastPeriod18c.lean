import Mathlib
import Collatz.Community.Ledger.FastPeriodChunk

/-! Chunks of the period-18 cycle certificate `check2 18`. -/

namespace CollatzConjecture.FastPeriod18c

open CollatzConjecture.FastPeriod CollatzConjecture.FastPeriodChunk

theorem c18_4 : (List.range' 131072 32768).all (body 18) = true := by decide +kernel

theorem c18_5 : (List.range' 163840 32768).all (body 18) = true := by decide +kernel

end CollatzConjecture.FastPeriod18c
