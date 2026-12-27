import Collatz.Community.Ledger.OneFamilyKraftLiveSourceFloorCore

/-! # Kraft live-source coverage, chunks 250..294 (part lean-c60f6270955c)

Each decoded chunk `i` of `TriplingMersenneSupport.chunks` is certified by
`OneFamilyKraftLiveSourceFloorSplit.chunk_of_checks` with its own literal drop certificates
(ray, residue mod the 2^27 period, clock). These are kernel computations. -/

namespace CollatzConjecture.OneFamilyKraftLiveSourceFloorSlices
open OneFamilyKraftLiveSourceFloorSplit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk_250 : ChunkSafe 250 :=
  chunk_of_checks 250 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_251 : ChunkSafe 251 :=
  chunk_of_checks 251 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_252 : ChunkSafe 252 :=
  chunk_of_checks 252 [⟨⟨5480127,2985984,140449690,76527504⟩,7542884,27⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_253 : ChunkSafe 253 :=
  chunk_of_checks 253 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_254 : ChunkSafe 254 :=
  chunk_of_checks 254 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_255 : ChunkSafe 255 :=
  chunk_of_checks 255 [⟨⟨3453855,2985984,29506186,25509168⟩,6729335,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_256 : ChunkSafe 256 :=
  chunk_of_checks 256 [⟨⟨5178111,2985984,398128042,229582512⟩,4349769,35⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_257 : ChunkSafe 257 :=
  chunk_of_checks 257 [⟨⟨3439743,2985984,176313754,153055008⟩,1576642,32⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_258 : ChunkSafe 258 :=
  chunk_of_checks 258 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_259 : ChunkSafe 259 :=
  chunk_of_checks 259 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_260 : ChunkSafe 260 :=
  chunk_of_checks 260 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_261 : ChunkSafe 261 :=
  chunk_of_checks 261 [⟨⟨3912607,2985984,33425290,25509168⟩,1953927,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_262 : ChunkSafe 262 :=
  chunk_of_checks 262 [⟨⟨3531679,2985984,30171034,25509168⟩,5095340,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_263 : ChunkSafe 263 :=
  chunk_of_checks 263 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_264 : ChunkSafe 264 :=
  chunk_of_checks 264 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_265 : ChunkSafe 265 :=
  chunk_of_checks 265 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_266 : ChunkSafe 266 :=
  chunk_of_checks 266 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_267 : ChunkSafe 267 :=
  chunk_of_checks 267 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_268 : ChunkSafe 268 :=
  chunk_of_checks 268 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_269 : ChunkSafe 269 :=
  chunk_of_checks 269 [⟨⟨3705855,2985984,1709586586,1377495072⟩,1913882,32⟩,
    ⟨⟨5364735,2985984,2474861626,1377495072⟩,2845949,32⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_270 : ChunkSafe 270 :=
  chunk_of_checks 270 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_271 : ChunkSafe 271 :=
  chunk_of_checks 271 [⟨⟨4442239,2985984,106613722,71663616⟩,3761,15⟩,
    ⟨⟨5781439,2985984,5487850,2834352⟩,1980573,13⟩,
    ⟨⟨4613023,2985984,118226746,76527504⟩,7663258,26⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_272 : ChunkSafe 272 :=
  chunk_of_checks 272 [⟨⟨3232303,2985984,9204490,8503056⟩,3671901,21⟩,
    ⟨⟨3405871,2985984,718426,629856⟩,1521252,16⟩,
    ⟨⟨4401199,2985984,928378,629856⟩,2919353,16⟩,
    ⟨⟨5396527,2985984,1138330,629856⟩,123150,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_273 : ChunkSafe 273 :=
  chunk_of_checks 273 [⟨⟨7599195,5971968,21639898,17006112⟩,1271112,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_274 : ChunkSafe 274 :=
  chunk_of_checks 274 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_275 : ChunkSafe 275 :=
  chunk_of_checks 275 [⟨⟨5996223,5971968,153676666,153055008⟩,560987,27⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_276 : ChunkSafe 276 :=
  chunk_of_checks 276 [⟨⟨10540575,5971968,135071722,76527504⟩,5015415,24⟩,
    ⟨⟨8992287,5971968,115231258,76527504⟩,6258172,24⟩,
    ⟨⟨10319391,5971968,132237370,76527504⟩,1597834,24⟩,
    ⟨⟨6805023,5971968,87202666,76527504⟩,2288255,24⟩,
    ⟨⟨10786335,5971968,138221002,76527504⟩,5084457,24⟩,
    ⟨⟨8795679,5971968,112711834,76527504⟩,7880660,24⟩,
    ⟨⟨7716543,5971968,197766586,153055008⟩,1044281,27⟩,
    ⟨⟨6831807,5971968,175091770,153055008⟩,4151173,27⟩,
    ⟨⟨10813119,5971968,277128442,153055008⟩,2753071,27⟩,
    ⟨⟨8822463,5971968,226110106,153055008⟩,1354970,27⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_277 : ChunkSafe 277 :=
  chunk_of_checks 277 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_278 : ChunkSafe 278 :=
  chunk_of_checks 278 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_279 : ChunkSafe 279 :=
  chunk_of_checks 279 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_280 : ChunkSafe 280 :=
  chunk_of_checks 280 [⟨⟨9526975,5971968,244165978,153055008⟩,3230612,27⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_281 : ChunkSafe 281 :=
  chunk_of_checks 281 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_282 : ChunkSafe 282 :=
  chunk_of_checks 282 [⟨⟨26265435,17915904,299179738,204073344⟩,670206,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_283 : ChunkSafe 283 :=
  chunk_of_checks 283 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_284 : ChunkSafe 284 :=
  chunk_of_checks 284 [⟨⟨32445567,17915904,1247316634,688747536⟩,551700,32⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_285 : ChunkSafe 285 :=
  chunk_of_checks 285 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_286 : ChunkSafe 286 :=
  chunk_of_checks 286 [⟨⟨28532671,17915904,121876858,76527504⟩,2721622,26⟩,
    ⟨⟨34504639,17915904,147386026,76527504⟩,8314027,26⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_287 : ChunkSafe 287 :=
  chunk_of_checks 287 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_288 : ChunkSafe 288 :=
  chunk_of_checks 288 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_289 : ChunkSafe 289 :=
  chunk_of_checks 289 [⟨⟨37686975,35831808,724406986,688747536⟩,1806417,27⟩,
    ⟨⟨62772351,35831808,2413180090,1377495072⟩,856953,32⟩,
    ⟨⟨42865791,35831808,1647905050,1377495072⟩,4119190,32⟩,
    ⟨⟨66753663,35831808,2566235098,1377495072⟩,2721088,32⟩,
    ⟨⟨70734975,35831808,2719290106,1377495072⟩,390919,32⟩,
    ⟨⟨62348415,35831808,44386714,25509168⟩,6720716,27⟩,
    ⟨⟨37868671,35831808,1455798970,1377495072⟩,2487113,32⟩,
    ⟨⟨61756543,35831808,2374129018,1377495072⟩,1089011,32⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_290 : ChunkSafe 290 :=
  chunk_of_checks 290 [⟨⟨63194239,35831808,134966602,76527504⟩,7625201,15⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_291 : ChunkSafe 291 :=
  chunk_of_checks 291 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_292 : ChunkSafe 292 :=
  chunk_of_checks 292 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_293 : ChunkSafe 293 :=
  chunk_of_checks 293 [⟨⟨557181055,429981696,892496314,688747536⟩,6317986,21⟩,
    ⟨⟨700508287,429981696,1122078826,688747536⟩,3521783,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_294 : ChunkSafe 294 :=
  chunk_of_checks 294 []
    (by decide +kernel) (by decide +kernel)

theorem span5 : Span 250 295 := by
  have s : Span 250 251 := span_single chunk_250
  have s : Span 250 252 := span_join s (span_single chunk_251)
  have s : Span 250 253 := span_join s (span_single chunk_252)
  have s : Span 250 254 := span_join s (span_single chunk_253)
  have s : Span 250 255 := span_join s (span_single chunk_254)
  have s : Span 250 256 := span_join s (span_single chunk_255)
  have s : Span 250 257 := span_join s (span_single chunk_256)
  have s : Span 250 258 := span_join s (span_single chunk_257)
  have s : Span 250 259 := span_join s (span_single chunk_258)
  have s : Span 250 260 := span_join s (span_single chunk_259)
  have s : Span 250 261 := span_join s (span_single chunk_260)
  have s : Span 250 262 := span_join s (span_single chunk_261)
  have s : Span 250 263 := span_join s (span_single chunk_262)
  have s : Span 250 264 := span_join s (span_single chunk_263)
  have s : Span 250 265 := span_join s (span_single chunk_264)
  have s : Span 250 266 := span_join s (span_single chunk_265)
  have s : Span 250 267 := span_join s (span_single chunk_266)
  have s : Span 250 268 := span_join s (span_single chunk_267)
  have s : Span 250 269 := span_join s (span_single chunk_268)
  have s : Span 250 270 := span_join s (span_single chunk_269)
  have s : Span 250 271 := span_join s (span_single chunk_270)
  have s : Span 250 272 := span_join s (span_single chunk_271)
  have s : Span 250 273 := span_join s (span_single chunk_272)
  have s : Span 250 274 := span_join s (span_single chunk_273)
  have s : Span 250 275 := span_join s (span_single chunk_274)
  have s : Span 250 276 := span_join s (span_single chunk_275)
  have s : Span 250 277 := span_join s (span_single chunk_276)
  have s : Span 250 278 := span_join s (span_single chunk_277)
  have s : Span 250 279 := span_join s (span_single chunk_278)
  have s : Span 250 280 := span_join s (span_single chunk_279)
  have s : Span 250 281 := span_join s (span_single chunk_280)
  have s : Span 250 282 := span_join s (span_single chunk_281)
  have s : Span 250 283 := span_join s (span_single chunk_282)
  have s : Span 250 284 := span_join s (span_single chunk_283)
  have s : Span 250 285 := span_join s (span_single chunk_284)
  have s : Span 250 286 := span_join s (span_single chunk_285)
  have s : Span 250 287 := span_join s (span_single chunk_286)
  have s : Span 250 288 := span_join s (span_single chunk_287)
  have s : Span 250 289 := span_join s (span_single chunk_288)
  have s : Span 250 290 := span_join s (span_single chunk_289)
  have s : Span 250 291 := span_join s (span_single chunk_290)
  have s : Span 250 292 := span_join s (span_single chunk_291)
  have s : Span 250 293 := span_join s (span_single chunk_292)
  have s : Span 250 294 := span_join s (span_single chunk_293)
  have s : Span 250 295 := span_join s (span_single chunk_294)
  exact s

#print axioms span5
end CollatzConjecture.OneFamilyKraftLiveSourceFloorSlices
