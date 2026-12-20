import Collatz.Community.Ledger.TauStep193834Defs

/-! Ray separation test of `TauStep193834Defs.sepOK` on chunks `236 ≤ i < 295` of the paper table. -/

namespace CollatzConjecture.TauStep193834Block4

open TauStep193834Defs

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem sep_236 : sepAt 236 = true := by decide +kernel
private theorem sep_237 : sepAt 237 = true := by decide +kernel
private theorem sep_238 : sepAt 238 = true := by decide +kernel
private theorem sep_239 : sepAt 239 = true := by decide +kernel
private theorem sep_240 : sepAt 240 = true := by decide +kernel
private theorem sep_241 : sepAt 241 = true := by decide +kernel
private theorem sep_242 : sepAt 242 = true := by decide +kernel
private theorem sep_243 : sepAt 243 = true := by decide +kernel
private theorem sep_244 : sepAt 244 = true := by decide +kernel
private theorem sep_245 : sepAt 245 = true := by decide +kernel
private theorem sep_246 : sepAt 246 = true := by decide +kernel
private theorem sep_247 : sepAt 247 = true := by decide +kernel
private theorem sep_248 : sepAt 248 = true := by decide +kernel
private theorem sep_249 : sepAt 249 = true := by decide +kernel
private theorem sep_250 : sepAt 250 = true := by decide +kernel
private theorem sep_251 : sepAt 251 = true := by decide +kernel
private theorem sep_252 : sepAt 252 = true := by decide +kernel
private theorem sep_253 : sepAt 253 = true := by decide +kernel
private theorem sep_254 : sepAt 254 = true := by decide +kernel
private theorem sep_255 : sepAt 255 = true := by decide +kernel
private theorem sep_256 : sepAt 256 = true := by decide +kernel
private theorem sep_257 : sepAt 257 = true := by decide +kernel
private theorem sep_258 : sepAt 258 = true := by decide +kernel
private theorem sep_259 : sepAt 259 = true := by decide +kernel
private theorem sep_260 : sepAt 260 = true := by decide +kernel
private theorem sep_261 : sepAt 261 = true := by decide +kernel
private theorem sep_262 : sepAt 262 = true := by decide +kernel
private theorem sep_263 : sepAt 263 = true := by decide +kernel
private theorem sep_264 : sepAt 264 = true := by decide +kernel
private theorem sep_265 : sepAt 265 = true := by decide +kernel
private theorem sep_266 : sepAt 266 = true := by decide +kernel
private theorem sep_267 : sepAt 267 = true := by decide +kernel
private theorem sep_268 : sepAt 268 = true := by decide +kernel
private theorem sep_269 : sepAt 269 = true := by decide +kernel
private theorem sep_270 : sepAt 270 = true := by decide +kernel
private theorem sep_271 : sepAt 271 = true := by decide +kernel
private theorem sep_272 : sepAt 272 = true := by decide +kernel
private theorem sep_273 : sepAt 273 = true := by decide +kernel
private theorem sep_274 : sepAt 274 = true := by decide +kernel
private theorem sep_275 : sepAt 275 = true := by decide +kernel
private theorem sep_276 : sepAt 276 = true := by decide +kernel
private theorem sep_277 : sepAt 277 = true := by decide +kernel
private theorem sep_278 : sepAt 278 = true := by decide +kernel
private theorem sep_279 : sepAt 279 = true := by decide +kernel
private theorem sep_280 : sepAt 280 = true := by decide +kernel
private theorem sep_281 : sepAt 281 = true := by decide +kernel
private theorem sep_282 : sepAt 282 = true := by decide +kernel
private theorem sep_283 : sepAt 283 = true := by decide +kernel
private theorem sep_284 : sepAt 284 = true := by decide +kernel
private theorem sep_285 : sepAt 285 = true := by decide +kernel
private theorem sep_286 : sepAt 286 = true := by decide +kernel
private theorem sep_287 : sepAt 287 = true := by decide +kernel
private theorem sep_288 : sepAt 288 = true := by decide +kernel
private theorem sep_289 : sepAt 289 = true := by decide +kernel
private theorem sep_290 : sepAt 290 = true := by decide +kernel
private theorem sep_291 : sepAt 291 = true := by decide +kernel
private theorem sep_292 : sepAt 292 = true := by decide +kernel
private theorem sep_293 : sepAt 293 = true := by decide +kernel
private theorem sep_294 : sepAt 294 = true := by decide +kernel

theorem block : ∀ i, 236 ≤ i → i < 295 → sepAt i = true := by
  intro i h1 h2
  interval_cases i
  · exact sep_236
  · exact sep_237
  · exact sep_238
  · exact sep_239
  · exact sep_240
  · exact sep_241
  · exact sep_242
  · exact sep_243
  · exact sep_244
  · exact sep_245
  · exact sep_246
  · exact sep_247
  · exact sep_248
  · exact sep_249
  · exact sep_250
  · exact sep_251
  · exact sep_252
  · exact sep_253
  · exact sep_254
  · exact sep_255
  · exact sep_256
  · exact sep_257
  · exact sep_258
  · exact sep_259
  · exact sep_260
  · exact sep_261
  · exact sep_262
  · exact sep_263
  · exact sep_264
  · exact sep_265
  · exact sep_266
  · exact sep_267
  · exact sep_268
  · exact sep_269
  · exact sep_270
  · exact sep_271
  · exact sep_272
  · exact sep_273
  · exact sep_274
  · exact sep_275
  · exact sep_276
  · exact sep_277
  · exact sep_278
  · exact sep_279
  · exact sep_280
  · exact sep_281
  · exact sep_282
  · exact sep_283
  · exact sep_284
  · exact sep_285
  · exact sep_286
  · exact sep_287
  · exact sep_288
  · exact sep_289
  · exact sep_290
  · exact sep_291
  · exact sep_292
  · exact sep_293
  · exact sep_294

end CollatzConjecture.TauStep193834Block4
