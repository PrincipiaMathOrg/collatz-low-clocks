import Collatz.Community.Ledger.SuffixSafeConePhysicalScreen

/-! Physical survivor checks for original decoded registry chunks 6 through 29. -/
namespace CollatzConjecture.SuffixSafeWallet.ConePhysicalRows
open ConePhysicalScreen
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
private theorem c006 : chunk 6=true := by decide +kernel
private theorem c007 : chunk 7=true := by decide +kernel
private theorem c008 : chunk 8=true := by decide +kernel
private theorem c009 : chunk 9=true := by decide +kernel
private theorem c010 : chunk 10=true := by decide +kernel
private theorem c011 : chunk 11=true := by decide +kernel
private theorem c012 : chunk 12=true := by decide +kernel
private theorem c013 : chunk 13=true := by decide +kernel
private theorem c014 : chunk 14=true := by decide +kernel
private theorem c015 : chunk 15=true := by decide +kernel
private theorem c016 : chunk 16=true := by decide +kernel
private theorem c017 : chunk 17=true := by decide +kernel
private theorem c018 : chunk 18=true := by decide +kernel
private theorem c019 : chunk 19=true := by decide +kernel
private theorem c020 : chunk 20=true := by decide +kernel
private theorem c021 : chunk 21=true := by decide +kernel
private theorem c022 : chunk 22=true := by decide +kernel
private theorem c023 : chunk 23=true := by decide +kernel
private theorem c024 : chunk 24=true := by decide +kernel
private theorem c025 : chunk 25=true := by decide +kernel
private theorem c026 : chunk 26=true := by decide +kernel
private theorem c027 : chunk 27=true := by decide +kernel
private theorem c028 : chunk 28=true := by decide +kernel
private theorem c029 : chunk 29=true := by decide +kernel
theorem range006 (i : ℕ) (low : 6 ≤ i) (high : i < 30) : chunk i=true := by
  interval_cases i
  · exact c006
  · exact c007
  · exact c008
  · exact c009
  · exact c010
  · exact c011
  · exact c012
  · exact c013
  · exact c014
  · exact c015
  · exact c016
  · exact c017
  · exact c018
  · exact c019
  · exact c020
  · exact c021
  · exact c022
  · exact c023
  · exact c024
  · exact c025
  · exact c026
  · exact c027
  · exact c028
  · exact c029
end CollatzConjecture.SuffixSafeWallet.ConePhysicalRows
