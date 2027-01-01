import Collatz.Community.Ledger.OriginalSparseSharpPriceCheck

/-! Kernel certificates for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseSharpPriceChunks4
open OriginalSparseSharpPriceCheck (checkAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_148 : checkAt 148 = true := by decide +kernel

private theorem checked_149 : checkAt 149 = true := by decide +kernel

private theorem checked_150 : checkAt 150 = true := by decide +kernel

private theorem checked_151 : checkAt 151 = true := by decide +kernel

private theorem checked_152 : checkAt 152 = true := by decide +kernel

private theorem checked_153 : checkAt 153 = true := by decide +kernel

private theorem checked_154 : checkAt 154 = true := by decide +kernel

private theorem checked_155 : checkAt 155 = true := by decide +kernel

private theorem checked_156 : checkAt 156 = true := by decide +kernel

private theorem checked_157 : checkAt 157 = true := by decide +kernel

private theorem checked_158 : checkAt 158 = true := by decide +kernel

private theorem checked_159 : checkAt 159 = true := by decide +kernel

private theorem checked_160 : checkAt 160 = true := by decide +kernel

private theorem checked_161 : checkAt 161 = true := by decide +kernel

private theorem checked_162 : checkAt 162 = true := by decide +kernel

private theorem checked_163 : checkAt 163 = true := by decide +kernel

private theorem checked_164 : checkAt 164 = true := by decide +kernel

private theorem checked_165 : checkAt 165 = true := by decide +kernel

private theorem checked_166 : checkAt 166 = true := by decide +kernel

private theorem checked_167 : checkAt 167 = true := by decide +kernel

private theorem checked_168 : checkAt 168 = true := by decide +kernel

private theorem checked_169 : checkAt 169 = true := by decide +kernel

private theorem checked_170 : checkAt 170 = true := by decide +kernel

private theorem checked_171 : checkAt 171 = true := by decide +kernel

private theorem checked_172 : checkAt 172 = true := by decide +kernel

private theorem checked_173 : checkAt 173 = true := by decide +kernel

private theorem checked_174 : checkAt 174 = true := by decide +kernel

private theorem checked_175 : checkAt 175 = true := by decide +kernel

private theorem checked_176 : checkAt 176 = true := by decide +kernel

private theorem checked_177 : checkAt 177 = true := by decide +kernel

private theorem checked_178 : checkAt 178 = true := by decide +kernel

private theorem checked_179 : checkAt 179 = true := by decide +kernel

private theorem checked_180 : checkAt 180 = true := by decide +kernel

private theorem checked_181 : checkAt 181 = true := by decide +kernel

private theorem checked_182 : checkAt 182 = true := by decide +kernel

private theorem checked_183 : checkAt 183 = true := by decide +kernel

private theorem checked_184 : checkAt 184 = true := by decide +kernel

theorem checked (i : Fin 37) : checkAt (148 + i.val) = true := by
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

end CollatzConjecture.OriginalSparseSharpPriceChunks4
