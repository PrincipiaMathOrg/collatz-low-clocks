import Collatz.Community.Ledger.SuffixSafeConePhysicalScreen

/-! Physical survivor checks for original decoded registry chunks 54 through 77. -/
namespace CollatzConjecture.SuffixSafeWallet.ConePhysicalRows
open ConePhysicalScreen
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
private theorem c054 : chunk 54=true := by decide +kernel
private theorem c055 : chunk 55=true := by decide +kernel
private theorem c056 : chunk 56=true := by decide +kernel
private theorem c057 : chunk 57=true := by decide +kernel
private theorem c058 : chunk 58=true := by decide +kernel
private theorem c059 : chunk 59=true := by decide +kernel
private theorem c060 : chunk 60=true := by decide +kernel
private theorem c061 : chunk 61=true := by decide +kernel
private theorem c062 : chunk 62=true := by decide +kernel
private theorem c063 : chunk 63=true := by decide +kernel
private theorem c064 : chunk 64=true := by decide +kernel
private theorem c065 : chunk 65=true := by decide +kernel
private theorem c066 : chunk 66=true := by decide +kernel
private theorem c067 : chunk 67=true := by decide +kernel
private theorem c068 : chunk 68=true := by decide +kernel
private theorem c069 : chunk 69=true := by decide +kernel
private theorem c070 : chunk 70=true := by decide +kernel
private theorem c071 : chunk 71=true := by decide +kernel
private theorem c072 : chunk 72=true := by decide +kernel
private theorem c073 : chunk 73=true := by decide +kernel
private theorem c074 : chunk 74=true := by decide +kernel
private theorem c075 : chunk 75=true := by decide +kernel
private theorem c076 : chunk 76=true := by decide +kernel
private theorem c077 : chunk 77=true := by decide +kernel
theorem range054 (i : ℕ) (low : 54 ≤ i) (high : i < 78) : chunk i=true := by
  interval_cases i
  · exact c054
  · exact c055
  · exact c056
  · exact c057
  · exact c058
  · exact c059
  · exact c060
  · exact c061
  · exact c062
  · exact c063
  · exact c064
  · exact c065
  · exact c066
  · exact c067
  · exact c068
  · exact c069
  · exact c070
  · exact c071
  · exact c072
  · exact c073
  · exact c074
  · exact c075
  · exact c076
  · exact c077
end CollatzConjecture.SuffixSafeWallet.ConePhysicalRows
