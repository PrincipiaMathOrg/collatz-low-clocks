import Collatz.Community.Ledger.SuffixSafeConePhysicalScreen

/-! Physical survivor checks for original decoded registry chunks 0 through 5. -/
namespace CollatzConjecture.SuffixSafeWallet.ConePhysicalRows
open ConePhysicalScreen
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
private theorem c000 : chunk 0=true := by decide +kernel
private theorem c001 : chunk 1=true := by decide +kernel
private theorem c002 : chunk 2=true := by decide +kernel
private theorem c003 : chunk 3=true := by decide +kernel
private theorem c004 : chunk 4=true := by decide +kernel
private theorem c005 : chunk 5=true := by decide +kernel
theorem range000 (i : ℕ) (low : 0 ≤ i) (high : i < 6) : chunk i=true := by
  interval_cases i
  · exact c000
  · exact c001
  · exact c002
  · exact c003
  · exact c004
  · exact c005
end CollatzConjecture.SuffixSafeWallet.ConePhysicalRows
