import Collatz.Community.Ledger.SuffixSafeConePhysicalScreen

/-! Physical survivor checks for original decoded registry chunks 30 through 53. -/
namespace CollatzConjecture.SuffixSafeWallet.ConePhysicalRows
open ConePhysicalScreen
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
private theorem c030 : chunk 30=true := by decide +kernel
private theorem c031 : chunk 31=true := by decide +kernel
private theorem c032 : chunk 32=true := by decide +kernel
private theorem c033 : chunk 33=true := by decide +kernel
private theorem c034 : chunk 34=true := by decide +kernel
private theorem c035 : chunk 35=true := by decide +kernel
private theorem c036 : chunk 36=true := by decide +kernel
private theorem c037 : chunk 37=true := by decide +kernel
private theorem c038 : chunk 38=true := by decide +kernel
private theorem c039 : chunk 39=true := by decide +kernel
private theorem c040 : chunk 40=true := by decide +kernel
private theorem c041 : chunk 41=true := by decide +kernel
private theorem c042 : chunk 42=true := by decide +kernel
private theorem c043 : chunk 43=true := by decide +kernel
private theorem c044 : chunk 44=true := by decide +kernel
private theorem c045 : chunk 45=true := by decide +kernel
private theorem c046 : chunk 46=true := by decide +kernel
private theorem c047 : chunk 47=true := by decide +kernel
private theorem c048 : chunk 48=true := by decide +kernel
private theorem c049 : chunk 49=true := by decide +kernel
private theorem c050 : chunk 50=true := by decide +kernel
private theorem c051 : chunk 51=true := by decide +kernel
private theorem c052 : chunk 52=true := by decide +kernel
private theorem c053 : chunk 53=true := by decide +kernel
theorem range030 (i : ℕ) (low : 30 ≤ i) (high : i < 54) : chunk i=true := by
  interval_cases i
  · exact c030
  · exact c031
  · exact c032
  · exact c033
  · exact c034
  · exact c035
  · exact c036
  · exact c037
  · exact c038
  · exact c039
  · exact c040
  · exact c041
  · exact c042
  · exact c043
  · exact c044
  · exact c045
  · exact c046
  · exact c047
  · exact c048
  · exact c049
  · exact c050
  · exact c051
  · exact c052
  · exact c053
end CollatzConjecture.SuffixSafeWallet.ConePhysicalRows
