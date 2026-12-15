import Collatz.Community.Ledger.OriginalSparseOtherPriceCheck

/-! Kernel certificates of the 185000 price test for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseOtherPriceChunks6
open OriginalSparseOtherPriceCheck (otherAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_222 : otherAt 222 = true := by decide +kernel

private theorem checked_223 : otherAt 223 = true := by decide +kernel

private theorem checked_224 : otherAt 224 = true := by decide +kernel

private theorem checked_225 : otherAt 225 = true := by decide +kernel

private theorem checked_226 : otherAt 226 = true := by decide +kernel

private theorem checked_227 : otherAt 227 = true := by decide +kernel

private theorem checked_228 : otherAt 228 = true := by decide +kernel

private theorem checked_229 : otherAt 229 = true := by decide +kernel

private theorem checked_230 : otherAt 230 = true := by decide +kernel

private theorem checked_231 : otherAt 231 = true := by decide +kernel

private theorem checked_232 : otherAt 232 = true := by decide +kernel

private theorem checked_233 : otherAt 233 = true := by decide +kernel

private theorem checked_234 : otherAt 234 = true := by decide +kernel

private theorem checked_235 : otherAt 235 = true := by decide +kernel

private theorem checked_236 : otherAt 236 = true := by decide +kernel

private theorem checked_237 : otherAt 237 = true := by decide +kernel

private theorem checked_238 : otherAt 238 = true := by decide +kernel

private theorem checked_239 : otherAt 239 = true := by decide +kernel

private theorem checked_240 : otherAt 240 = true := by decide +kernel

private theorem checked_241 : otherAt 241 = true := by decide +kernel

private theorem checked_242 : otherAt 242 = true := by decide +kernel

private theorem checked_243 : otherAt 243 = true := by decide +kernel

private theorem checked_244 : otherAt 244 = true := by decide +kernel

private theorem checked_245 : otherAt 245 = true := by decide +kernel

private theorem checked_246 : otherAt 246 = true := by decide +kernel

private theorem checked_247 : otherAt 247 = true := by decide +kernel

private theorem checked_248 : otherAt 248 = true := by decide +kernel

private theorem checked_249 : otherAt 249 = true := by decide +kernel

private theorem checked_250 : otherAt 250 = true := by decide +kernel

private theorem checked_251 : otherAt 251 = true := by decide +kernel

private theorem checked_252 : otherAt 252 = true := by decide +kernel

private theorem checked_253 : otherAt 253 = true := by decide +kernel

private theorem checked_254 : otherAt 254 = true := by decide +kernel

private theorem checked_255 : otherAt 255 = true := by decide +kernel

private theorem checked_256 : otherAt 256 = true := by decide +kernel

private theorem checked_257 : otherAt 257 = true := by decide +kernel

private theorem checked_258 : otherAt 258 = true := by decide +kernel

theorem checked (i : Fin 37) : otherAt (222 + i.val) = true := by
  fin_cases i
  · exact checked_222
  · exact checked_223
  · exact checked_224
  · exact checked_225
  · exact checked_226
  · exact checked_227
  · exact checked_228
  · exact checked_229
  · exact checked_230
  · exact checked_231
  · exact checked_232
  · exact checked_233
  · exact checked_234
  · exact checked_235
  · exact checked_236
  · exact checked_237
  · exact checked_238
  · exact checked_239
  · exact checked_240
  · exact checked_241
  · exact checked_242
  · exact checked_243
  · exact checked_244
  · exact checked_245
  · exact checked_246
  · exact checked_247
  · exact checked_248
  · exact checked_249
  · exact checked_250
  · exact checked_251
  · exact checked_252
  · exact checked_253
  · exact checked_254
  · exact checked_255
  · exact checked_256
  · exact checked_257
  · exact checked_258

#print axioms checked

end CollatzConjecture.OriginalSparseOtherPriceChunks6
