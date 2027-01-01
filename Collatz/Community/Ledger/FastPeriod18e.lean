import Mathlib
import Collatz.Community.Ledger.FastPeriodChunk

/-! Chunks of the period-18 cycle certificate `check2 18`. -/

namespace CollatzConjecture.FastPeriod18e

open CollatzConjecture.FastPeriod CollatzConjecture.FastPeriodChunk

theorem c18_7 : (List.range' 229376 32768).all (body 18) = true := by decide +kernel

end CollatzConjecture.FastPeriod18e
