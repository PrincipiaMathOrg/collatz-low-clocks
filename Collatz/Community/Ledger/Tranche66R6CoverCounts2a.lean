import Mathlib
import Collatz.Community.Ledger.Tranche66R6CoverCountsBase
namespace CollatzConjecture.Tranche66R6Cover
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_class2 : countBits L (missingMask &&& classMask 2) = 2372 := by decide +kernel
end CollatzConjecture.Tranche66R6Cover

-- retry after OOM
