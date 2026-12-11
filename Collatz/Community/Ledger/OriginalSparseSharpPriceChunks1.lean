import Collatz.Community.Ledger.OriginalSparseSharpPriceCheck

/-! Kernel certificates for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseSharpPriceChunks1
open OriginalSparseSharpPriceCheck (checkAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_037 : checkAt 37 = true := by decide +kernel

private theorem checked_038 : checkAt 38 = true := by decide +kernel

private theorem checked_039 : checkAt 39 = true := by decide +kernel

private theorem checked_040 : checkAt 40 = true := by decide +kernel

private theorem checked_041 : checkAt 41 = true := by decide +kernel

private theorem checked_042 : checkAt 42 = true := by decide +kernel

private theorem checked_043 : checkAt 43 = true := by decide +kernel

private theorem checked_044 : checkAt 44 = true := by decide +kernel

private theorem checked_045 : checkAt 45 = true := by decide +kernel

private theorem checked_046 : checkAt 46 = true := by decide +kernel

private theorem checked_047 : checkAt 47 = true := by decide +kernel

private theorem checked_048 : checkAt 48 = true := by decide +kernel

private theorem checked_049 : checkAt 49 = true := by decide +kernel

private theorem checked_050 : checkAt 50 = true := by decide +kernel

private theorem checked_051 : checkAt 51 = true := by decide +kernel

private theorem checked_052 : checkAt 52 = true := by decide +kernel

private theorem checked_053 : checkAt 53 = true := by decide +kernel

private theorem checked_054 : checkAt 54 = true := by decide +kernel

private theorem checked_055 : checkAt 55 = true := by decide +kernel

private theorem checked_056 : checkAt 56 = true := by decide +kernel

private theorem checked_057 : checkAt 57 = true := by decide +kernel

private theorem checked_058 : checkAt 58 = true := by decide +kernel

private theorem checked_059 : checkAt 59 = true := by decide +kernel

private theorem checked_060 : checkAt 60 = true := by decide +kernel

private theorem checked_061 : checkAt 61 = true := by decide +kernel

private theorem checked_062 : checkAt 62 = true := by decide +kernel

private theorem checked_063 : checkAt 63 = true := by decide +kernel

private theorem checked_064 : checkAt 64 = true := by decide +kernel

private theorem checked_065 : checkAt 65 = true := by decide +kernel

private theorem checked_066 : checkAt 66 = true := by decide +kernel

private theorem checked_067 : checkAt 67 = true := by decide +kernel

private theorem checked_068 : checkAt 68 = true := by decide +kernel

private theorem checked_069 : checkAt 69 = true := by decide +kernel

private theorem checked_070 : checkAt 70 = true := by decide +kernel

private theorem checked_071 : checkAt 71 = true := by decide +kernel

private theorem checked_072 : checkAt 72 = true := by decide +kernel

private theorem checked_073 : checkAt 73 = true := by decide +kernel

theorem checked (i : Fin 37) : checkAt (37 + i.val) = true := by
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

end CollatzConjecture.OriginalSparseSharpPriceChunks1
