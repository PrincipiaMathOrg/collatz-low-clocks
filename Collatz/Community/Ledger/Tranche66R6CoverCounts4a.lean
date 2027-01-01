import Mathlib
import Collatz.Community.Ledger.Tranche66R6CoverCountsBase
namespace CollatzConjecture.Tranche66R6Cover
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_class26 : countBits L (missingMask &&& classMask 26) = 4298 := by decide +kernel
end CollatzConjecture.Tranche66R6Cover
