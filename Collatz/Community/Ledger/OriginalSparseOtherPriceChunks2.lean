import Collatz.Community.Ledger.OriginalSparseOtherPriceCheck

/-! Kernel certificates of the 185000 price test for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseOtherPriceChunks2
open OriginalSparseOtherPriceCheck (otherAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_074 : otherAt 74 = true := by decide +kernel

private theorem checked_075 : otherAt 75 = true := by decide +kernel

private theorem checked_076 : otherAt 76 = true := by decide +kernel

private theorem checked_077 : otherAt 77 = true := by decide +kernel

private theorem checked_078 : otherAt 78 = true := by decide +kernel

private theorem checked_079 : otherAt 79 = true := by decide +kernel

private theorem checked_080 : otherAt 80 = true := by decide +kernel

private theorem checked_081 : otherAt 81 = true := by decide +kernel

private theorem checked_082 : otherAt 82 = true := by decide +kernel

private theorem checked_083 : otherAt 83 = true := by decide +kernel

private theorem checked_084 : otherAt 84 = true := by decide +kernel

private theorem checked_085 : otherAt 85 = true := by decide +kernel

private theorem checked_086 : otherAt 86 = true := by decide +kernel

private theorem checked_087 : otherAt 87 = true := by decide +kernel

private theorem checked_088 : otherAt 88 = true := by decide +kernel

private theorem checked_089 : otherAt 89 = true := by decide +kernel

private theorem checked_090 : otherAt 90 = true := by decide +kernel

private theorem checked_091 : otherAt 91 = true := by decide +kernel

private theorem checked_092 : otherAt 92 = true := by decide +kernel

private theorem checked_093 : otherAt 93 = true := by decide +kernel

private theorem checked_094 : otherAt 94 = true := by decide +kernel

private theorem checked_095 : otherAt 95 = true := by decide +kernel

private theorem checked_096 : otherAt 96 = true := by decide +kernel

private theorem checked_097 : otherAt 97 = true := by decide +kernel

private theorem checked_098 : otherAt 98 = true := by decide +kernel

private theorem checked_099 : otherAt 99 = true := by decide +kernel

private theorem checked_100 : otherAt 100 = true := by decide +kernel

private theorem checked_101 : otherAt 101 = true := by decide +kernel

private theorem checked_102 : otherAt 102 = true := by decide +kernel

private theorem checked_103 : otherAt 103 = true := by decide +kernel

private theorem checked_104 : otherAt 104 = true := by decide +kernel

private theorem checked_105 : otherAt 105 = true := by decide +kernel

private theorem checked_106 : otherAt 106 = true := by decide +kernel

private theorem checked_107 : otherAt 107 = true := by decide +kernel

private theorem checked_108 : otherAt 108 = true := by decide +kernel

private theorem checked_109 : otherAt 109 = true := by decide +kernel

private theorem checked_110 : otherAt 110 = true := by decide +kernel

theorem checked (i : Fin 37) : otherAt (74 + i.val) = true := by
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

end CollatzConjecture.OriginalSparseOtherPriceChunks2
