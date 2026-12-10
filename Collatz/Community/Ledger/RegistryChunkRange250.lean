import Collatz.Community.Ledger.RegistryPermutationChecks

/-! Individually kernel-checked canonical registry chunks. Each computation proves the original check through the verified dyadic-witness implementation. -/
namespace CollatzConjecture.RegistryChunkCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_250 : RegistryChunkData.chunkOK 250=true := RegistryPermutationChecks.cert_sound (i:=250) (by decide +kernel)
private theorem checked_251 : RegistryChunkData.chunkOK 251=true := RegistryPermutationChecks.cert_sound (i:=251) (by decide +kernel)
private theorem checked_252 : RegistryChunkData.chunkOK 252=true := RegistryPermutationChecks.cert_sound (i:=252) (by decide +kernel)
private theorem checked_253 : RegistryChunkData.chunkOK 253=true := RegistryPermutationChecks.cert_sound (i:=253) (by decide +kernel)
private theorem checked_254 : RegistryChunkData.chunkOK 254=true := RegistryPermutationChecks.cert_sound (i:=254) (by decide +kernel)
private theorem checked_255 : RegistryChunkData.chunkOK 255=true := RegistryPermutationChecks.cert_sound (i:=255) (by decide +kernel)
private theorem checked_256 : RegistryChunkData.chunkOK 256=true := RegistryPermutationChecks.cert_sound (i:=256) (by decide +kernel)
private theorem checked_257 : RegistryChunkData.chunkOK 257=true := RegistryPermutationChecks.cert_sound (i:=257) (by decide +kernel)
private theorem checked_258 : RegistryChunkData.chunkOK 258=true := RegistryPermutationChecks.cert_sound (i:=258) (by decide +kernel)
private theorem checked_259 : RegistryChunkData.chunkOK 259=true := RegistryPermutationChecks.cert_sound (i:=259) (by decide +kernel)
private theorem checked_260 : RegistryChunkData.chunkOK 260=true := RegistryPermutationChecks.cert_sound (i:=260) (by decide +kernel)
private theorem checked_261 : RegistryChunkData.chunkOK 261=true := RegistryPermutationChecks.cert_sound (i:=261) (by decide +kernel)
private theorem checked_262 : RegistryChunkData.chunkOK 262=true := RegistryPermutationChecks.cert_sound (i:=262) (by decide +kernel)
private theorem checked_263 : RegistryChunkData.chunkOK 263=true := RegistryPermutationChecks.cert_sound (i:=263) (by decide +kernel)
private theorem checked_264 : RegistryChunkData.chunkOK 264=true := RegistryPermutationChecks.cert_sound (i:=264) (by decide +kernel)
private theorem checked_265 : RegistryChunkData.chunkOK 265=true := RegistryPermutationChecks.cert_sound (i:=265) (by decide +kernel)
private theorem checked_266 : RegistryChunkData.chunkOK 266=true := RegistryPermutationChecks.cert_sound (i:=266) (by decide +kernel)
private theorem checked_267 : RegistryChunkData.chunkOK 267=true := RegistryPermutationChecks.cert_sound (i:=267) (by decide +kernel)
private theorem checked_268 : RegistryChunkData.chunkOK 268=true := RegistryPermutationChecks.cert_sound (i:=268) (by decide +kernel)
private theorem checked_269 : RegistryChunkData.chunkOK 269=true := RegistryPermutationChecks.cert_sound (i:=269) (by decide +kernel)
private theorem checked_270 : RegistryChunkData.chunkOK 270=true := RegistryPermutationChecks.cert_sound (i:=270) (by decide +kernel)
private theorem checked_271 : RegistryChunkData.chunkOK 271=true := RegistryPermutationChecks.cert_sound (i:=271) (by decide +kernel)
private theorem checked_272 : RegistryChunkData.chunkOK 272=true := RegistryPermutationChecks.cert_sound (i:=272) (by decide +kernel)
private theorem checked_273 : RegistryChunkData.chunkOK 273=true := RegistryPermutationChecks.cert_sound (i:=273) (by decide +kernel)
private theorem checked_274 : RegistryChunkData.chunkOK 274=true := RegistryPermutationChecks.cert_sound (i:=274) (by decide +kernel)
private theorem checked_275 : RegistryChunkData.chunkOK 275=true := RegistryPermutationChecks.cert_sound (i:=275) (by decide +kernel)
private theorem checked_276 : RegistryChunkData.chunkOK 276=true := RegistryPermutationChecks.cert_sound (i:=276) (by decide +kernel)
private theorem checked_277 : RegistryChunkData.chunkOK 277=true := RegistryPermutationChecks.cert_sound (i:=277) (by decide +kernel)
private theorem checked_278 : RegistryChunkData.chunkOK 278=true := RegistryPermutationChecks.cert_sound (i:=278) (by decide +kernel)
private theorem checked_279 : RegistryChunkData.chunkOK 279=true := RegistryPermutationChecks.cert_sound (i:=279) (by decide +kernel)
private theorem checked_280 : RegistryChunkData.chunkOK 280=true := RegistryPermutationChecks.cert_sound (i:=280) (by decide +kernel)
private theorem checked_281 : RegistryChunkData.chunkOK 281=true := RegistryPermutationChecks.cert_sound (i:=281) (by decide +kernel)
private theorem checked_282 : RegistryChunkData.chunkOK 282=true := RegistryPermutationChecks.cert_sound (i:=282) (by decide +kernel)
private theorem checked_283 : RegistryChunkData.chunkOK 283=true := RegistryPermutationChecks.cert_sound (i:=283) (by decide +kernel)
private theorem checked_284 : RegistryChunkData.chunkOK 284=true := RegistryPermutationChecks.cert_sound (i:=284) (by decide +kernel)
private theorem checked_285 : RegistryChunkData.chunkOK 285=true := RegistryPermutationChecks.cert_sound (i:=285) (by decide +kernel)
private theorem checked_286 : RegistryChunkData.chunkOK 286=true := RegistryPermutationChecks.cert_sound (i:=286) (by decide +kernel)
private theorem checked_287 : RegistryChunkData.chunkOK 287=true := RegistryPermutationChecks.cert_sound (i:=287) (by decide +kernel)
private theorem checked_288 : RegistryChunkData.chunkOK 288=true := RegistryPermutationChecks.cert_sound (i:=288) (by decide +kernel)
private theorem checked_289 : RegistryChunkData.chunkOK 289=true := RegistryPermutationChecks.cert_sound (i:=289) (by decide +kernel)
private theorem checked_290 : RegistryChunkData.chunkOK 290=true := RegistryPermutationChecks.cert_sound (i:=290) (by decide +kernel)
private theorem checked_291 : RegistryChunkData.chunkOK 291=true := RegistryPermutationChecks.cert_sound (i:=291) (by decide +kernel)
private theorem checked_292 : RegistryChunkData.chunkOK 292=true := RegistryPermutationChecks.cert_sound (i:=292) (by decide +kernel)
private theorem checked_293 : RegistryChunkData.chunkOK 293=true := RegistryPermutationChecks.cert_sound (i:=293) (by decide +kernel)
private theorem checked_294 : RegistryChunkData.chunkOK 294=true := RegistryPermutationChecks.cert_sound (i:=294) (by decide +kernel)

theorem range_250_295 (i : ℕ) (lo : 250 ≤ i) (hi : i < 295) : RegistryChunkData.chunkOK i=true := by
  interval_cases i
  · exact checked_250
  · exact checked_251
  · exact checked_252
  · exact checked_253
  · exact checked_254
  · exact checked_255
  · exact checked_256
  · exact checked_257
  · exact checked_258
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

end CollatzConjecture.RegistryChunkCertificates
