import Collatz.Community.Ledger.OriginalSparseOtherPriceCheck

/-! Kernel certificates of the 185000 price test for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseOtherPriceChunks1
open OriginalSparseOtherPriceCheck (otherAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_037 : otherAt 37 = true := by decide +kernel

private theorem checked_038 : otherAt 38 = true := by decide +kernel

private theorem checked_039 : otherAt 39 = true := by decide +kernel

private theorem checked_040 : otherAt 40 = true := by decide +kernel

private theorem checked_041 : otherAt 41 = true := by decide +kernel

private theorem checked_042 : otherAt 42 = true := by decide +kernel

private theorem checked_043 : otherAt 43 = true := by decide +kernel

private theorem checked_044 : otherAt 44 = true := by decide +kernel

private theorem checked_045 : otherAt 45 = true := by decide +kernel

private theorem checked_046 : otherAt 46 = true := by decide +kernel

private theorem checked_047 : otherAt 47 = true := by decide +kernel

private theorem checked_048 : otherAt 48 = true := by decide +kernel

private theorem checked_049 : otherAt 49 = true := by decide +kernel

private theorem checked_050 : otherAt 50 = true := by decide +kernel

private theorem checked_051 : otherAt 51 = true := by decide +kernel

private theorem checked_052 : otherAt 52 = true := by decide +kernel

private theorem checked_053 : otherAt 53 = true := by decide +kernel

private theorem checked_054 : otherAt 54 = true := by decide +kernel

private theorem checked_055 : otherAt 55 = true := by decide +kernel

private theorem checked_056 : otherAt 56 = true := by decide +kernel

private theorem checked_057 : otherAt 57 = true := by decide +kernel

private theorem checked_058 : otherAt 58 = true := by decide +kernel

private theorem checked_059 : otherAt 59 = true := by decide +kernel

private theorem checked_060 : otherAt 60 = true := by decide +kernel

private theorem checked_061 : otherAt 61 = true := by decide +kernel

private theorem checked_062 : otherAt 62 = true := by decide +kernel

private theorem checked_063 : otherAt 63 = true := by decide +kernel

private theorem checked_064 : otherAt 64 = true := by decide +kernel

private theorem checked_065 : otherAt 65 = true := by decide +kernel

private theorem checked_066 : otherAt 66 = true := by decide +kernel

private theorem checked_067 : otherAt 67 = true := by decide +kernel

private theorem checked_068 : otherAt 68 = true := by decide +kernel

private theorem checked_069 : otherAt 69 = true := by decide +kernel

private theorem checked_070 : otherAt 70 = true := by decide +kernel

private theorem checked_071 : otherAt 71 = true := by decide +kernel

private theorem checked_072 : otherAt 72 = true := by decide +kernel

private theorem checked_073 : otherAt 73 = true := by decide +kernel

theorem checked (i : Fin 37) : otherAt (37 + i.val) = true := by
  fin_cases i
  · exact checked_037
  · exact checked_038
  · exact checked_039
  · exact checked_040
  · exact checked_041
  · exact checked_042
  · exact checked_043
  · exact checked_044
  · exact checked_045
  · exact checked_046
  · exact checked_047
  · exact checked_048
  · exact checked_049
  · exact checked_050
  · exact checked_051
  · exact checked_052
  · exact checked_053
  · exact checked_054
  · exact checked_055
  · exact checked_056
  · exact checked_057
  · exact checked_058
  · exact checked_059
  · exact checked_060
  · exact checked_061
  · exact checked_062
  · exact checked_063
  · exact checked_064
  · exact checked_065
  · exact checked_066
  · exact checked_067
  · exact checked_068
  · exact checked_069
  · exact checked_070
  · exact checked_071
  · exact checked_072
  · exact checked_073

#print axioms checked

end CollatzConjecture.OriginalSparseOtherPriceChunks1
