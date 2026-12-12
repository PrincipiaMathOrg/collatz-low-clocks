import Collatz.Community.Ledger.OriginalSparseSharpPriceCheck

/-! Kernel certificates for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseSharpPriceChunks3
open OriginalSparseSharpPriceCheck (checkAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_111 : checkAt 111 = true := by decide +kernel

private theorem checked_112 : checkAt 112 = true := by decide +kernel

private theorem checked_113 : checkAt 113 = true := by decide +kernel

private theorem checked_114 : checkAt 114 = true := by decide +kernel

private theorem checked_115 : checkAt 115 = true := by decide +kernel

private theorem checked_116 : checkAt 116 = true := by decide +kernel

private theorem checked_117 : checkAt 117 = true := by decide +kernel

private theorem checked_118 : checkAt 118 = true := by decide +kernel

private theorem checked_119 : checkAt 119 = true := by decide +kernel

private theorem checked_120 : checkAt 120 = true := by decide +kernel

private theorem checked_121 : checkAt 121 = true := by decide +kernel

private theorem checked_122 : checkAt 122 = true := by decide +kernel

private theorem checked_123 : checkAt 123 = true := by decide +kernel

private theorem checked_124 : checkAt 124 = true := by decide +kernel

private theorem checked_125 : checkAt 125 = true := by decide +kernel

private theorem checked_126 : checkAt 126 = true := by decide +kernel

private theorem checked_127 : checkAt 127 = true := by decide +kernel

private theorem checked_128 : checkAt 128 = true := by decide +kernel

private theorem checked_129 : checkAt 129 = true := by decide +kernel

private theorem checked_130 : checkAt 130 = true := by decide +kernel

private theorem checked_131 : checkAt 131 = true := by decide +kernel

private theorem checked_132 : checkAt 132 = true := by decide +kernel

private theorem checked_133 : checkAt 133 = true := by decide +kernel

private theorem checked_134 : checkAt 134 = true := by decide +kernel

private theorem checked_135 : checkAt 135 = true := by decide +kernel

private theorem checked_136 : checkAt 136 = true := by decide +kernel

private theorem checked_137 : checkAt 137 = true := by decide +kernel

private theorem checked_138 : checkAt 138 = true := by decide +kernel

private theorem checked_139 : checkAt 139 = true := by decide +kernel

private theorem checked_140 : checkAt 140 = true := by decide +kernel

private theorem checked_141 : checkAt 141 = true := by decide +kernel

private theorem checked_142 : checkAt 142 = true := by decide +kernel

private theorem checked_143 : checkAt 143 = true := by decide +kernel

private theorem checked_144 : checkAt 144 = true := by decide +kernel

private theorem checked_145 : checkAt 145 = true := by decide +kernel

private theorem checked_146 : checkAt 146 = true := by decide +kernel

private theorem checked_147 : checkAt 147 = true := by decide +kernel

theorem checked (i : Fin 37) : checkAt (111 + i.val) = true := by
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

end CollatzConjecture.OriginalSparseSharpPriceChunks3
