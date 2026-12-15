import Collatz.Community.Ledger.OriginalSparseSharpPriceCheck

/-! Kernel certificates for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseSharpPriceChunks7
open OriginalSparseSharpPriceCheck (checkAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_259 : checkAt 259 = true := by decide +kernel

private theorem checked_260 : checkAt 260 = true := by decide +kernel

private theorem checked_261 : checkAt 261 = true := by decide +kernel

private theorem checked_262 : checkAt 262 = true := by decide +kernel

private theorem checked_263 : checkAt 263 = true := by decide +kernel

private theorem checked_264 : checkAt 264 = true := by decide +kernel

private theorem checked_265 : checkAt 265 = true := by decide +kernel

private theorem checked_266 : checkAt 266 = true := by decide +kernel

private theorem checked_267 : checkAt 267 = true := by decide +kernel

private theorem checked_268 : checkAt 268 = true := by decide +kernel

private theorem checked_269 : checkAt 269 = true := by decide +kernel

private theorem checked_270 : checkAt 270 = true := by decide +kernel

private theorem checked_271 : checkAt 271 = true := by decide +kernel

private theorem checked_272 : checkAt 272 = true := by decide +kernel

private theorem checked_273 : checkAt 273 = true := by decide +kernel

private theorem checked_274 : checkAt 274 = true := by decide +kernel

private theorem checked_275 : checkAt 275 = true := by decide +kernel

private theorem checked_276 : checkAt 276 = true := by decide +kernel

private theorem checked_277 : checkAt 277 = true := by decide +kernel

private theorem checked_278 : checkAt 278 = true := by decide +kernel

private theorem checked_279 : checkAt 279 = true := by decide +kernel

private theorem checked_280 : checkAt 280 = true := by decide +kernel

private theorem checked_281 : checkAt 281 = true := by decide +kernel

private theorem checked_282 : checkAt 282 = true := by decide +kernel

private theorem checked_283 : checkAt 283 = true := by decide +kernel

private theorem checked_284 : checkAt 284 = true := by decide +kernel

private theorem checked_285 : checkAt 285 = true := by decide +kernel

private theorem checked_286 : checkAt 286 = true := by decide +kernel

private theorem checked_287 : checkAt 287 = true := by decide +kernel

private theorem checked_288 : checkAt 288 = true := by decide +kernel

private theorem checked_289 : checkAt 289 = true := by decide +kernel

private theorem checked_290 : checkAt 290 = true := by decide +kernel

private theorem checked_291 : checkAt 291 = true := by decide +kernel

private theorem checked_292 : checkAt 292 = true := by decide +kernel

private theorem checked_293 : checkAt 293 = true := by decide +kernel

private theorem checked_294 : checkAt 294 = true := by decide +kernel

theorem checked (i : Fin 36) : checkAt (259 + i.val) = true := by
  fin_cases i
  · exact checked_259
  · exact checked_260
  · exact checked_261
  · exact checked_262
  · exact checked_263
  · exact checked_264
  · exact checked_265
  · exact checked_266
  · exact checked_267
  · exact checked_268
  · exact checked_269
  · exact checked_270
  · exact checked_271
  · exact checked_272
  · exact checked_273
  · exact checked_274
  · exact checked_275
  · exact checked_276
  · exact checked_277
  · exact checked_278
  · exact checked_279
  · exact checked_280
  · exact checked_281
  · exact checked_282
  · exact checked_283
  · exact checked_284
  · exact checked_285
  · exact checked_286
  · exact checked_287
  · exact checked_288
  · exact checked_289
  · exact checked_290
  · exact checked_291
  · exact checked_292
  · exact checked_293
  · exact checked_294

#print axioms checked

end CollatzConjecture.OriginalSparseSharpPriceChunks7
