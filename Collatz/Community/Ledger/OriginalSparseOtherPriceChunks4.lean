import Collatz.Community.Ledger.OriginalSparseOtherPriceCheck

/-! Kernel certificates of the 185000 price test for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseOtherPriceChunks4
open OriginalSparseOtherPriceCheck (otherAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_148 : otherAt 148 = true := by decide +kernel

private theorem checked_149 : otherAt 149 = true := by decide +kernel

private theorem checked_150 : otherAt 150 = true := by decide +kernel

private theorem checked_151 : otherAt 151 = true := by decide +kernel

private theorem checked_152 : otherAt 152 = true := by decide +kernel

private theorem checked_153 : otherAt 153 = true := by decide +kernel

private theorem checked_154 : otherAt 154 = true := by decide +kernel

private theorem checked_155 : otherAt 155 = true := by decide +kernel

private theorem checked_156 : otherAt 156 = true := by decide +kernel

private theorem checked_157 : otherAt 157 = true := by decide +kernel

private theorem checked_158 : otherAt 158 = true := by decide +kernel

private theorem checked_159 : otherAt 159 = true := by decide +kernel

private theorem checked_160 : otherAt 160 = true := by decide +kernel

private theorem checked_161 : otherAt 161 = true := by decide +kernel

private theorem checked_162 : otherAt 162 = true := by decide +kernel

private theorem checked_163 : otherAt 163 = true := by decide +kernel

private theorem checked_164 : otherAt 164 = true := by decide +kernel

private theorem checked_165 : otherAt 165 = true := by decide +kernel

private theorem checked_166 : otherAt 166 = true := by decide +kernel

private theorem checked_167 : otherAt 167 = true := by decide +kernel

private theorem checked_168 : otherAt 168 = true := by decide +kernel

private theorem checked_169 : otherAt 169 = true := by decide +kernel

private theorem checked_170 : otherAt 170 = true := by decide +kernel

private theorem checked_171 : otherAt 171 = true := by decide +kernel

private theorem checked_172 : otherAt 172 = true := by decide +kernel

private theorem checked_173 : otherAt 173 = true := by decide +kernel

private theorem checked_174 : otherAt 174 = true := by decide +kernel

private theorem checked_175 : otherAt 175 = true := by decide +kernel

private theorem checked_176 : otherAt 176 = true := by decide +kernel

private theorem checked_177 : otherAt 177 = true := by decide +kernel

private theorem checked_178 : otherAt 178 = true := by decide +kernel

private theorem checked_179 : otherAt 179 = true := by decide +kernel

private theorem checked_180 : otherAt 180 = true := by decide +kernel

private theorem checked_181 : otherAt 181 = true := by decide +kernel

private theorem checked_182 : otherAt 182 = true := by decide +kernel

private theorem checked_183 : otherAt 183 = true := by decide +kernel

private theorem checked_184 : otherAt 184 = true := by decide +kernel

theorem checked (i : Fin 37) : otherAt (148 + i.val) = true := by
  fin_cases i
  · exact checked_148
  · exact checked_149
  · exact checked_150
  · exact checked_151
  · exact checked_152
  · exact checked_153
  · exact checked_154
  · exact checked_155
  · exact checked_156
  · exact checked_157
  · exact checked_158
  · exact checked_159
  · exact checked_160
  · exact checked_161
  · exact checked_162
  · exact checked_163
  · exact checked_164
  · exact checked_165
  · exact checked_166
  · exact checked_167
  · exact checked_168
  · exact checked_169
  · exact checked_170
  · exact checked_171
  · exact checked_172
  · exact checked_173
  · exact checked_174
  · exact checked_175
  · exact checked_176
  · exact checked_177
  · exact checked_178
  · exact checked_179
  · exact checked_180
  · exact checked_181
  · exact checked_182
  · exact checked_183
  · exact checked_184

#print axioms checked

end CollatzConjecture.OriginalSparseOtherPriceChunks4
