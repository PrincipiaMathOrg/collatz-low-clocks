import Collatz.Community.Ledger.FourRiseCoverData
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 4096
namespace CollatzConjecture.FourRiseCover
private theorem case_1 : aBand 1=true := by decide +kernel
private theorem case_2 : aBand 2=true := by decide +kernel
private theorem case_3 : aBand 3=true := by decide +kernel
theorem range01_verified : checkBand 1 3=true := by
  rw [checkBand,List.all_eq_true]
  intro a ha
  have hlow : 1≤a := (List.mem_range'_1.mp ha).1
  have hhigh : a<4 := (List.mem_range'_1.mp ha).2
  interval_cases a
  · exact case_1
  · exact case_2
  · exact case_3
end CollatzConjecture.FourRiseCover
