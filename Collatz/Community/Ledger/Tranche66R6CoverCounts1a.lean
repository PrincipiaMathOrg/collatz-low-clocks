import Mathlib
import Collatz.Community.Ledger.Tranche66R6CoverCountsBase
namespace CollatzConjecture.Tranche66R6Cover
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_missingMask : countBits L missingMask = 16668 := by decide +kernel
end CollatzConjecture.Tranche66R6Cover
