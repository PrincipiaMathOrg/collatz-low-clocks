import Collatz.Community.Ledger.OriginalSparseOtherPriceCheck

/-! Kernel certificates of the 185000 price test for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseOtherPriceChunks7
open OriginalSparseOtherPriceCheck (otherAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_259 : otherAt 259 = true := by decide +kernel

private theorem checked_260 : otherAt 260 = true := by decide +kernel

private theorem checked_261 : otherAt 261 = true := by decide +kernel

private theorem checked_262 : otherAt 262 = true := by decide +kernel

private theorem checked_263 : otherAt 263 = true := by decide +kernel

private theorem checked_264 : otherAt 264 = true := by decide +kernel

private theorem checked_265 : otherAt 265 = true := by decide +kernel

private theorem checked_266 : otherAt 266 = true := by decide +kernel

private theorem checked_267 : otherAt 267 = true := by decide +kernel

private theorem checked_268 : otherAt 268 = true := by decide +kernel

private theorem checked_269 : otherAt 269 = true := by decide +kernel

private theorem checked_270 : otherAt 270 = true := by decide +kernel

private theorem checked_271 : otherAt 271 = true := by decide +kernel

private theorem checked_272 : otherAt 272 = true := by decide +kernel

private theorem checked_273 : otherAt 273 = true := by decide +kernel

private theorem checked_274 : otherAt 274 = true := by decide +kernel

private theorem checked_275 : otherAt 275 = true := by decide +kernel

private theorem checked_276 : otherAt 276 = true := by decide +kernel

private theorem checked_277 : otherAt 277 = true := by decide +kernel

private theorem checked_278 : otherAt 278 = true := by decide +kernel

private theorem checked_279 : otherAt 279 = true := by decide +kernel

private theorem checked_280 : otherAt 280 = true := by decide +kernel

private theorem checked_281 : otherAt 281 = true := by decide +kernel

private theorem checked_282 : otherAt 282 = true := by decide +kernel

private theorem checked_283 : otherAt 283 = true := by decide +kernel

private theorem checked_284 : otherAt 284 = true := by decide +kernel

private theorem checked_285 : otherAt 285 = true := by decide +kernel

private theorem checked_286 : otherAt 286 = true := by decide +kernel

private theorem checked_287 : otherAt 287 = true := by decide +kernel

private theorem checked_288 : otherAt 288 = true := by decide +kernel

private theorem checked_289 : otherAt 289 = true := by decide +kernel

private theorem checked_290 : otherAt 290 = true := by decide +kernel

private theorem checked_291 : otherAt 291 = true := by decide +kernel

private theorem checked_292 : otherAt 292 = true := by decide +kernel

private theorem checked_293 : otherAt 293 = true := by decide +kernel

private theorem checked_294 : otherAt 294 = true := by decide +kernel

theorem checked (i : Fin 36) : otherAt (259 + i.val) = true := by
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

end CollatzConjecture.OriginalSparseOtherPriceChunks7
