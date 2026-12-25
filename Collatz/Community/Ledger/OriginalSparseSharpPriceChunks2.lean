import Collatz.Community.Ledger.OriginalSparseSharpPriceCheck

/-! Kernel certificates for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseSharpPriceChunks2
open OriginalSparseSharpPriceCheck (checkAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_074 : checkAt 74 = true := by decide +kernel

private theorem checked_075 : checkAt 75 = true := by decide +kernel

private theorem checked_076 : checkAt 76 = true := by decide +kernel

private theorem checked_077 : checkAt 77 = true := by decide +kernel

private theorem checked_078 : checkAt 78 = true := by decide +kernel

private theorem checked_079 : checkAt 79 = true := by decide +kernel

private theorem checked_080 : checkAt 80 = true := by decide +kernel

private theorem checked_081 : checkAt 81 = true := by decide +kernel

private theorem checked_082 : checkAt 82 = true := by decide +kernel

private theorem checked_083 : checkAt 83 = true := by decide +kernel

private theorem checked_084 : checkAt 84 = true := by decide +kernel

private theorem checked_085 : checkAt 85 = true := by decide +kernel

private theorem checked_086 : checkAt 86 = true := by decide +kernel

private theorem checked_087 : checkAt 87 = true := by decide +kernel

private theorem checked_088 : checkAt 88 = true := by decide +kernel

private theorem checked_089 : checkAt 89 = true := by decide +kernel

private theorem checked_090 : checkAt 90 = true := by decide +kernel

private theorem checked_091 : checkAt 91 = true := by decide +kernel

private theorem checked_092 : checkAt 92 = true := by decide +kernel

private theorem checked_093 : checkAt 93 = true := by decide +kernel

private theorem checked_094 : checkAt 94 = true := by decide +kernel

private theorem checked_095 : checkAt 95 = true := by decide +kernel

private theorem checked_096 : checkAt 96 = true := by decide +kernel

private theorem checked_097 : checkAt 97 = true := by decide +kernel

private theorem checked_098 : checkAt 98 = true := by decide +kernel

private theorem checked_099 : checkAt 99 = true := by decide +kernel

private theorem checked_100 : checkAt 100 = true := by decide +kernel

private theorem checked_101 : checkAt 101 = true := by decide +kernel

private theorem checked_102 : checkAt 102 = true := by decide +kernel

private theorem checked_103 : checkAt 103 = true := by decide +kernel

private theorem checked_104 : checkAt 104 = true := by decide +kernel

private theorem checked_105 : checkAt 105 = true := by decide +kernel

private theorem checked_106 : checkAt 106 = true := by decide +kernel

private theorem checked_107 : checkAt 107 = true := by decide +kernel

private theorem checked_108 : checkAt 108 = true := by decide +kernel

private theorem checked_109 : checkAt 109 = true := by decide +kernel

private theorem checked_110 : checkAt 110 = true := by decide +kernel

theorem checked (i : Fin 37) : checkAt (74 + i.val) = true := by
  fin_cases i
  · exact checked_074
  · exact checked_075
  · exact checked_076
  · exact checked_077
  · exact checked_078
  · exact checked_079
  · exact checked_080
  · exact checked_081
  · exact checked_082
  · exact checked_083
  · exact checked_084
  · exact checked_085
  · exact checked_086
  · exact checked_087
  · exact checked_088
  · exact checked_089
  · exact checked_090
  · exact checked_091
  · exact checked_092
  · exact checked_093
  · exact checked_094
  · exact checked_095
  · exact checked_096
  · exact checked_097
  · exact checked_098
  · exact checked_099
  · exact checked_100
  · exact checked_101
  · exact checked_102
  · exact checked_103
  · exact checked_104
  · exact checked_105
  · exact checked_106
  · exact checked_107
  · exact checked_108
  · exact checked_109
  · exact checked_110

#print axioms checked

end CollatzConjecture.OriginalSparseSharpPriceChunks2
