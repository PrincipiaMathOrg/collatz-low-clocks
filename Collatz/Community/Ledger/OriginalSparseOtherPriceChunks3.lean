import Collatz.Community.Ledger.OriginalSparseOtherPriceCheck

/-! Kernel certificates of the 185000 price test for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseOtherPriceChunks3
open OriginalSparseOtherPriceCheck (otherAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_111 : otherAt 111 = true := by decide +kernel

private theorem checked_112 : otherAt 112 = true := by decide +kernel

private theorem checked_113 : otherAt 113 = true := by decide +kernel

private theorem checked_114 : otherAt 114 = true := by decide +kernel

private theorem checked_115 : otherAt 115 = true := by decide +kernel

private theorem checked_116 : otherAt 116 = true := by decide +kernel

private theorem checked_117 : otherAt 117 = true := by decide +kernel

private theorem checked_118 : otherAt 118 = true := by decide +kernel

private theorem checked_119 : otherAt 119 = true := by decide +kernel

private theorem checked_120 : otherAt 120 = true := by decide +kernel

private theorem checked_121 : otherAt 121 = true := by decide +kernel

private theorem checked_122 : otherAt 122 = true := by decide +kernel

private theorem checked_123 : otherAt 123 = true := by decide +kernel

private theorem checked_124 : otherAt 124 = true := by decide +kernel

private theorem checked_125 : otherAt 125 = true := by decide +kernel

private theorem checked_126 : otherAt 126 = true := by decide +kernel

private theorem checked_127 : otherAt 127 = true := by decide +kernel

private theorem checked_128 : otherAt 128 = true := by decide +kernel

private theorem checked_129 : otherAt 129 = true := by decide +kernel

private theorem checked_130 : otherAt 130 = true := by decide +kernel

private theorem checked_131 : otherAt 131 = true := by decide +kernel

private theorem checked_132 : otherAt 132 = true := by decide +kernel

private theorem checked_133 : otherAt 133 = true := by decide +kernel

private theorem checked_134 : otherAt 134 = true := by decide +kernel

private theorem checked_135 : otherAt 135 = true := by decide +kernel

private theorem checked_136 : otherAt 136 = true := by decide +kernel

private theorem checked_137 : otherAt 137 = true := by decide +kernel

private theorem checked_138 : otherAt 138 = true := by decide +kernel

private theorem checked_139 : otherAt 139 = true := by decide +kernel

private theorem checked_140 : otherAt 140 = true := by decide +kernel

private theorem checked_141 : otherAt 141 = true := by decide +kernel

private theorem checked_142 : otherAt 142 = true := by decide +kernel

private theorem checked_143 : otherAt 143 = true := by decide +kernel

private theorem checked_144 : otherAt 144 = true := by decide +kernel

private theorem checked_145 : otherAt 145 = true := by decide +kernel

private theorem checked_146 : otherAt 146 = true := by decide +kernel

private theorem checked_147 : otherAt 147 = true := by decide +kernel

theorem checked (i : Fin 37) : otherAt (111 + i.val) = true := by
  fin_cases i
  · exact checked_111
  · exact checked_112
  · exact checked_113
  · exact checked_114
  · exact checked_115
  · exact checked_116
  · exact checked_117
  · exact checked_118
  · exact checked_119
  · exact checked_120
  · exact checked_121
  · exact checked_122
  · exact checked_123
  · exact checked_124
  · exact checked_125
  · exact checked_126
  · exact checked_127
  · exact checked_128
  · exact checked_129
  · exact checked_130
  · exact checked_131
  · exact checked_132
  · exact checked_133
  · exact checked_134
  · exact checked_135
  · exact checked_136
  · exact checked_137
  · exact checked_138
  · exact checked_139
  · exact checked_140
  · exact checked_141
  · exact checked_142
  · exact checked_143
  · exact checked_144
  · exact checked_145
  · exact checked_146
  · exact checked_147

#print axioms checked

end CollatzConjecture.OriginalSparseOtherPriceChunks3
