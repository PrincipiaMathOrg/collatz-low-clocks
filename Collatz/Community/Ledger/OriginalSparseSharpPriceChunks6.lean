import Collatz.Community.Ledger.OriginalSparseSharpPriceCheck

/-! Kernel certificates for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseSharpPriceChunks6
open OriginalSparseSharpPriceCheck (checkAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_222 : checkAt 222 = true := by decide +kernel

private theorem checked_223 : checkAt 223 = true := by decide +kernel

private theorem checked_224 : checkAt 224 = true := by decide +kernel

private theorem checked_225 : checkAt 225 = true := by decide +kernel

private theorem checked_226 : checkAt 226 = true := by decide +kernel

private theorem checked_227 : checkAt 227 = true := by decide +kernel

private theorem checked_228 : checkAt 228 = true := by decide +kernel

private theorem checked_229 : checkAt 229 = true := by decide +kernel

private theorem checked_230 : checkAt 230 = true := by decide +kernel

private theorem checked_231 : checkAt 231 = true := by decide +kernel

private theorem checked_232 : checkAt 232 = true := by decide +kernel

private theorem checked_233 : checkAt 233 = true := by decide +kernel

private theorem checked_234 : checkAt 234 = true := by decide +kernel

private theorem checked_235 : checkAt 235 = true := by decide +kernel

private theorem checked_236 : checkAt 236 = true := by decide +kernel

private theorem checked_237 : checkAt 237 = true := by decide +kernel

private theorem checked_238 : checkAt 238 = true := by decide +kernel

private theorem checked_239 : checkAt 239 = true := by decide +kernel

private theorem checked_240 : checkAt 240 = true := by decide +kernel

private theorem checked_241 : checkAt 241 = true := by decide +kernel

private theorem checked_242 : checkAt 242 = true := by decide +kernel

private theorem checked_243 : checkAt 243 = true := by decide +kernel

private theorem checked_244 : checkAt 244 = true := by decide +kernel

private theorem checked_245 : checkAt 245 = true := by decide +kernel

private theorem checked_246 : checkAt 246 = true := by decide +kernel

private theorem checked_247 : checkAt 247 = true := by decide +kernel

private theorem checked_248 : checkAt 248 = true := by decide +kernel

private theorem checked_249 : checkAt 249 = true := by decide +kernel

private theorem checked_250 : checkAt 250 = true := by decide +kernel

private theorem checked_251 : checkAt 251 = true := by decide +kernel

private theorem checked_252 : checkAt 252 = true := by decide +kernel

private theorem checked_253 : checkAt 253 = true := by decide +kernel

private theorem checked_254 : checkAt 254 = true := by decide +kernel

private theorem checked_255 : checkAt 255 = true := by decide +kernel

private theorem checked_256 : checkAt 256 = true := by decide +kernel

private theorem checked_257 : checkAt 257 = true := by decide +kernel

private theorem checked_258 : checkAt 258 = true := by decide +kernel

theorem checked (i : Fin 37) : checkAt (222 + i.val) = true := by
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

end CollatzConjecture.OriginalSparseSharpPriceChunks6
