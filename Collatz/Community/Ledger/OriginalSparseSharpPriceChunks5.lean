import Collatz.Community.Ledger.OriginalSparseSharpPriceCheck

/-! Kernel certificates for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseSharpPriceChunks5
open OriginalSparseSharpPriceCheck (checkAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_185 : checkAt 185 = true := by decide +kernel

private theorem checked_186 : checkAt 186 = true := by decide +kernel

private theorem checked_187 : checkAt 187 = true := by decide +kernel

private theorem checked_188 : checkAt 188 = true := by decide +kernel

private theorem checked_189 : checkAt 189 = true := by decide +kernel

private theorem checked_190 : checkAt 190 = true := by decide +kernel

private theorem checked_191 : checkAt 191 = true := by decide +kernel

private theorem checked_192 : checkAt 192 = true := by decide +kernel

private theorem checked_193 : checkAt 193 = true := by decide +kernel

private theorem checked_194 : checkAt 194 = true := by decide +kernel

private theorem checked_195 : checkAt 195 = true := by decide +kernel

private theorem checked_196 : checkAt 196 = true := by decide +kernel

private theorem checked_197 : checkAt 197 = true := by decide +kernel

private theorem checked_198 : checkAt 198 = true := by decide +kernel

private theorem checked_199 : checkAt 199 = true := by decide +kernel

private theorem checked_200 : checkAt 200 = true := by decide +kernel

private theorem checked_201 : checkAt 201 = true := by decide +kernel

private theorem checked_202 : checkAt 202 = true := by decide +kernel

private theorem checked_203 : checkAt 203 = true := by decide +kernel

private theorem checked_204 : checkAt 204 = true := by decide +kernel

private theorem checked_205 : checkAt 205 = true := by decide +kernel

private theorem checked_206 : checkAt 206 = true := by decide +kernel

private theorem checked_207 : checkAt 207 = true := by decide +kernel

private theorem checked_208 : checkAt 208 = true := by decide +kernel

private theorem checked_209 : checkAt 209 = true := by decide +kernel

private theorem checked_210 : checkAt 210 = true := by decide +kernel

private theorem checked_211 : checkAt 211 = true := by decide +kernel

private theorem checked_212 : checkAt 212 = true := by decide +kernel

private theorem checked_213 : checkAt 213 = true := by decide +kernel

private theorem checked_214 : checkAt 214 = true := by decide +kernel

private theorem checked_215 : checkAt 215 = true := by decide +kernel

private theorem checked_216 : checkAt 216 = true := by decide +kernel

private theorem checked_217 : checkAt 217 = true := by decide +kernel

private theorem checked_218 : checkAt 218 = true := by decide +kernel

private theorem checked_219 : checkAt 219 = true := by decide +kernel

private theorem checked_220 : checkAt 220 = true := by decide +kernel

private theorem checked_221 : checkAt 221 = true := by decide +kernel

theorem checked (i : Fin 37) : checkAt (185 + i.val) = true := by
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

end CollatzConjecture.OriginalSparseSharpPriceChunks5
