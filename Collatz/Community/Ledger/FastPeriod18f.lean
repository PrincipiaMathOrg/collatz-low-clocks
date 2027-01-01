import Mathlib
import Collatz.Community.Ledger.FastPeriodChunk

/-! Chunks of the period-18 cycle certificate `check2 18`. -/

namespace CollatzConjecture.FastPeriod18f

open CollatzConjecture.FastPeriod CollatzConjecture.FastPeriodChunk

theorem c18_6b : (List.range' 212992 16384).all (body 18) = true := by decide +kernel

end CollatzConjecture.FastPeriod18f
