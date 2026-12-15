import Collatz.Community.Ledger.OriginalSparseOtherPriceCheck

/-! Kernel certificates of the 185000 price test for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseOtherPriceChunks5
open OriginalSparseOtherPriceCheck (otherAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_185 : otherAt 185 = true := by decide +kernel

private theorem checked_186 : otherAt 186 = true := by decide +kernel

private theorem checked_187 : otherAt 187 = true := by decide +kernel

private theorem checked_188 : otherAt 188 = true := by decide +kernel

private theorem checked_189 : otherAt 189 = true := by decide +kernel

private theorem checked_190 : otherAt 190 = true := by decide +kernel

private theorem checked_191 : otherAt 191 = true := by decide +kernel

private theorem checked_192 : otherAt 192 = true := by decide +kernel

private theorem checked_193 : otherAt 193 = true := by decide +kernel

private theorem checked_194 : otherAt 194 = true := by decide +kernel

private theorem checked_195 : otherAt 195 = true := by decide +kernel

private theorem checked_196 : otherAt 196 = true := by decide +kernel

private theorem checked_197 : otherAt 197 = true := by decide +kernel

private theorem checked_198 : otherAt 198 = true := by decide +kernel

private theorem checked_199 : otherAt 199 = true := by decide +kernel

private theorem checked_200 : otherAt 200 = true := by decide +kernel

private theorem checked_201 : otherAt 201 = true := by decide +kernel

private theorem checked_202 : otherAt 202 = true := by decide +kernel

private theorem checked_203 : otherAt 203 = true := by decide +kernel

private theorem checked_204 : otherAt 204 = true := by decide +kernel

private theorem checked_205 : otherAt 205 = true := by decide +kernel

private theorem checked_206 : otherAt 206 = true := by decide +kernel

private theorem checked_207 : otherAt 207 = true := by decide +kernel

private theorem checked_208 : otherAt 208 = true := by decide +kernel

private theorem checked_209 : otherAt 209 = true := by decide +kernel

private theorem checked_210 : otherAt 210 = true := by decide +kernel

private theorem checked_211 : otherAt 211 = true := by decide +kernel

private theorem checked_212 : otherAt 212 = true := by decide +kernel

private theorem checked_213 : otherAt 213 = true := by decide +kernel

private theorem checked_214 : otherAt 214 = true := by decide +kernel

private theorem checked_215 : otherAt 215 = true := by decide +kernel

private theorem checked_216 : otherAt 216 = true := by decide +kernel

private theorem checked_217 : otherAt 217 = true := by decide +kernel

private theorem checked_218 : otherAt 218 = true := by decide +kernel

private theorem checked_219 : otherAt 219 = true := by decide +kernel

private theorem checked_220 : otherAt 220 = true := by decide +kernel

private theorem checked_221 : otherAt 221 = true := by decide +kernel

theorem checked (i : Fin 37) : otherAt (185 + i.val) = true := by
  fin_cases i
  · exact checked_185
  · exact checked_186
  · exact checked_187
  · exact checked_188
  · exact checked_189
  · exact checked_190
  · exact checked_191
  · exact checked_192
  · exact checked_193
  · exact checked_194
  · exact checked_195
  · exact checked_196
  · exact checked_197
  · exact checked_198
  · exact checked_199
  · exact checked_200
  · exact checked_201
  · exact checked_202
  · exact checked_203
  · exact checked_204
  · exact checked_205
  · exact checked_206
  · exact checked_207
  · exact checked_208
  · exact checked_209
  · exact checked_210
  · exact checked_211
  · exact checked_212
  · exact checked_213
  · exact checked_214
  · exact checked_215
  · exact checked_216
  · exact checked_217
  · exact checked_218
  · exact checked_219
  · exact checked_220
  · exact checked_221

#print axioms checked

end CollatzConjecture.OriginalSparseOtherPriceChunks5
