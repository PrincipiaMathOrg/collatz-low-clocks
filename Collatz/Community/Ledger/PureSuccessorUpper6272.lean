import Collatz.Community.Ledger.PureSuccessorUpper6144
import Collatz.Community.Ledger.PureSuccessorExactClock

namespace CollatzConjecture.PureSuccessorUpper6272
open PureSuccessorUpper4096 (Paid)
open MixedLateSquare

abbrev Tight (t : ℕ) := PureSuccessorExactClock.Receipt t (exponent t/19)

set_option exponentiation.threshold 430000
set_option maxRecDepth 190000
set_option maxHeartbeats 24000000


private theorem row6272 : Tight 6272 := PureSuccessorExactClock.certifyWithin 6272 (exponent 6272/19) 19077 (by decide +kernel)
private theorem row6273 : Tight 6273 := PureSuccessorExactClock.certifyWithin 6273 (exponent 6273/19) 19620 (by decide +kernel)
private theorem row6274 : Tight 6274 := PureSuccessorExactClock.certifyWithin 6274 (exponent 6274/19) 19223 (by decide +kernel)
private theorem row6275 : Tight 6275 := PureSuccessorExactClock.certifyWithin 6275 (exponent 6275/19) 20161 (by decide +kernel)
private theorem row6276 : Tight 6276 := PureSuccessorExactClock.certifyWithin 6276 (exponent 6276/19) 19813 (by decide +kernel)
private theorem row6277 : Tight 6277 := PureSuccessorExactClock.certifyWithin 6277 (exponent 6277/19) 19429 (by decide +kernel)
private theorem row6278 : Tight 6278 := PureSuccessorExactClock.certifyWithin 6278 (exponent 6278/19) 19729 (by decide +kernel)
private theorem row6279 : Tight 6279 := PureSuccessorExactClock.certifyWithin 6279 (exponent 6279/19) 19489 (by decide +kernel)
private theorem row6280 : Tight 6280 := PureSuccessorExactClock.certifyWithin 6280 (exponent 6280/19) 19261 (by decide +kernel)
private theorem row6281 : Tight 6281 := PureSuccessorExactClock.certifyWithin 6281 (exponent 6281/19) 19380 (by decide +kernel)
private theorem row6282 : Tight 6282 := PureSuccessorExactClock.certifyWithin 6282 (exponent 6282/19) 19129 (by decide +kernel)
private theorem row6283 : Tight 6283 := PureSuccessorExactClock.certifyWithin 6283 (exponent 6283/19) 19839 (by decide +kernel)
private theorem row6284 : Tight 6284 := PureSuccessorExactClock.certifyWithin 6284 (exponent 6284/19) 21357 (by decide +kernel)
private theorem row6285 : Tight 6285 := PureSuccessorExactClock.certifyWithin 6285 (exponent 6285/19) 20944 (by decide +kernel)
private theorem row6286 : Tight 6286 := PureSuccessorExactClock.certifyWithin 6286 (exponent 6286/19) 19982 (by decide +kernel)
private theorem row6287 : Tight 6287 := PureSuccessorExactClock.certifyWithin 6287 (exponent 6287/19) 19583 (by decide +kernel)
private theorem row6288 : Tight 6288 := PureSuccessorExactClock.certifyWithin 6288 (exponent 6288/19) 19288 (by decide +kernel)
private theorem row6289 : Tight 6289 := PureSuccessorExactClock.certifyWithin 6289 (exponent 6289/19) 19050 (by decide +kernel)
private theorem row6290 : Tight 6290 := PureSuccessorExactClock.certifyWithin 6290 (exponent 6290/19) 19094 (by decide +kernel)
private theorem row6291 : Tight 6291 := PureSuccessorExactClock.certifyWithin 6291 (exponent 6291/19) 20061 (by decide +kernel)
private theorem row6292 : Tight 6292 := PureSuccessorExactClock.certifyWithin 6292 (exponent 6292/19) 19775 (by decide +kernel)
private theorem row6293 : Tight 6293 := PureSuccessorExactClock.certifyWithin 6293 (exponent 6293/19) 19446 (by decide +kernel)
private theorem row6294 : Tight 6294 := PureSuccessorExactClock.certifyWithin 6294 (exponent 6294/19) 19083 (by decide +kernel)
private theorem row6295 : Tight 6295 := PureSuccessorExactClock.certifyWithin 6295 (exponent 6295/19) 18780 (by decide +kernel)
private theorem row6296 : Tight 6296 := PureSuccessorExactClock.certifyWithin 6296 (exponent 6296/19) 19446 (by decide +kernel)
private theorem row6297 : Tight 6297 := PureSuccessorExactClock.certifyWithin 6297 (exponent 6297/19) 19573 (by decide +kernel)
private theorem row6298 : Tight 6298 := PureSuccessorExactClock.certifyWithin 6298 (exponent 6298/19) 19472 (by decide +kernel)
private theorem row6299 : Tight 6299 := PureSuccessorExactClock.certifyWithin 6299 (exponent 6299/19) 19224 (by decide +kernel)
private theorem row6300 : Tight 6300 := PureSuccessorExactClock.certifyWithin 6300 (exponent 6300/19) 19646 (by decide +kernel)
private theorem row6301 : Tight 6301 := PureSuccessorExactClock.certifyWithin 6301 (exponent 6301/19) 19396 (by decide +kernel)
private theorem row6302 : Tight 6302 := PureSuccessorExactClock.certifyWithin 6302 (exponent 6302/19) 19777 (by decide +kernel)
private theorem row6303 : Tight 6303 := PureSuccessorExactClock.certifyWithin 6303 (exponent 6303/19) 19577 (by decide +kernel)
private theorem row6304 : Tight 6304 := PureSuccessorExactClock.certifyWithin 6304 (exponent 6304/19) 19308 (by decide +kernel)
private theorem row6305 : Tight 6305 := PureSuccessorExactClock.certifyWithin 6305 (exponent 6305/19) 19334 (by decide +kernel)
private theorem row6306 : Tight 6306 := PureSuccessorExactClock.certifyWithin 6306 (exponent 6306/19) 20395 (by decide +kernel)
private theorem row6307 : Tight 6307 := PureSuccessorExactClock.certifyWithin 6307 (exponent 6307/19) 19029 (by decide +kernel)
private theorem row6308 : Tight 6308 := PureSuccessorExactClock.certifyWithin 6308 (exponent 6308/19) 19599 (by decide +kernel)
private theorem row6309 : Tight 6309 := PureSuccessorExactClock.certifyWithin 6309 (exponent 6309/19) 19342 (by decide +kernel)
private theorem row6310 : Tight 6310 := PureSuccessorExactClock.certifyWithin 6310 (exponent 6310/19) 19612 (by decide +kernel)
private theorem row6311 : Tight 6311 := PureSuccessorExactClock.certifyWithin 6311 (exponent 6311/19) 19318 (by decide +kernel)
private theorem row6312 : Tight 6312 := PureSuccessorExactClock.certifyWithin 6312 (exponent 6312/19) 19070 (by decide +kernel)
private theorem row6313 : Tight 6313 := PureSuccessorExactClock.certifyWithin 6313 (exponent 6313/19) 19636 (by decide +kernel)
private theorem row6314 : Tight 6314 := PureSuccessorExactClock.certifyWithin 6314 (exponent 6314/19) 19231 (by decide +kernel)
private theorem row6315 : Tight 6315 := PureSuccessorExactClock.certifyWithin 6315 (exponent 6315/19) 20149 (by decide +kernel)
private theorem row6316 : Tight 6316 := PureSuccessorExactClock.certifyWithin 6316 (exponent 6316/19) 19793 (by decide +kernel)
private theorem row6317 : Tight 6317 := PureSuccessorExactClock.certifyWithin 6317 (exponent 6317/19) 20066 (by decide +kernel)
private theorem row6318 : Tight 6318 := PureSuccessorExactClock.certifyWithin 6318 (exponent 6318/19) 19829 (by decide +kernel)
private theorem row6319 : Tight 6319 := PureSuccessorExactClock.certifyWithin 6319 (exponent 6319/19) 19838 (by decide +kernel)
private theorem row6320 : Tight 6320 := PureSuccessorExactClock.certifyWithin 6320 (exponent 6320/19) 19542 (by decide +kernel)
private theorem row6321 : Tight 6321 := PureSuccessorExactClock.certifyWithin 6321 (exponent 6321/19) 19951 (by decide +kernel)
private theorem row6322 : Tight 6322 := PureSuccessorExactClock.certifyWithin 6322 (exponent 6322/19) 19549 (by decide +kernel)
private theorem row6323 : Tight 6323 := PureSuccessorExactClock.certifyWithin 6323 (exponent 6323/19) 19300 (by decide +kernel)
private theorem row6324 : Tight 6324 := PureSuccessorExactClock.certifyWithin 6324 (exponent 6324/19) 20204 (by decide +kernel)
private theorem row6325 : Tight 6325 := PureSuccessorExactClock.certifyWithin 6325 (exponent 6325/19) 19898 (by decide +kernel)
private theorem row6326 : Tight 6326 := PureSuccessorExactClock.certifyWithin 6326 (exponent 6326/19) 19698 (by decide +kernel)
private theorem row6327 : Tight 6327 := PureSuccessorExactClock.certifyWithin 6327 (exponent 6327/19) 19270 (by decide +kernel)
private theorem row6328 : Tight 6328 := PureSuccessorExactClock.certifyWithin 6328 (exponent 6328/19) 18927 (by decide +kernel)
private theorem row6329 : Tight 6329 := PureSuccessorExactClock.certifyWithin 6329 (exponent 6329/19) 18580 (by decide +kernel)
private theorem row6330 : Tight 6330 := PureSuccessorExactClock.certifyWithin 6330 (exponent 6330/19) 20131 (by decide +kernel)
private theorem row6331 : Tight 6331 := PureSuccessorExactClock.certifyWithin 6331 (exponent 6331/19) 19780 (by decide +kernel)
private theorem row6332 : Tight 6332 := PureSuccessorExactClock.certifyWithin 6332 (exponent 6332/19) 19458 (by decide +kernel)
private theorem row6333 : Tight 6333 := PureSuccessorExactClock.certifyWithin 6333 (exponent 6333/19) 20186 (by decide +kernel)
private theorem row6334 : Tight 6334 := PureSuccessorExactClock.certifyWithin 6334 (exponent 6334/19) 19857 (by decide +kernel)
private theorem row6335 : Tight 6335 := PureSuccessorExactClock.certifyWithin 6335 (exponent 6335/19) 19495 (by decide +kernel)
private theorem row6336 : Tight 6336 := PureSuccessorExactClock.certifyWithin 6336 (exponent 6336/19) 19175 (by decide +kernel)
private theorem row6337 : Tight 6337 := PureSuccessorExactClock.certifyWithin 6337 (exponent 6337/19) 18868 (by decide +kernel)
private theorem row6338 : Tight 6338 := PureSuccessorExactClock.certifyWithin 6338 (exponent 6338/19) 19752 (by decide +kernel)
private theorem row6339 : Tight 6339 := PureSuccessorExactClock.certifyWithin 6339 (exponent 6339/19) 19437 (by decide +kernel)
private theorem row6340 : Tight 6340 := PureSuccessorExactClock.certifyWithin 6340 (exponent 6340/19) 19206 (by decide +kernel)
private theorem row6341 : Tight 6341 := PureSuccessorExactClock.certifyWithin 6341 (exponent 6341/19) 19964 (by decide +kernel)
private theorem row6342 : Tight 6342 := PureSuccessorExactClock.certifyWithin 6342 (exponent 6342/19) 19764 (by decide +kernel)
private theorem row6343 : Tight 6343 := PureSuccessorExactClock.certifyWithin 6343 (exponent 6343/19) 20527 (by decide +kernel)
private theorem row6344 : Tight 6344 := PureSuccessorExactClock.certifyWithin 6344 (exponent 6344/19) 20229 (by decide +kernel)
private theorem row6345 : Tight 6345 := PureSuccessorExactClock.certifyWithin 6345 (exponent 6345/19) 19987 (by decide +kernel)
private theorem row6346 : Tight 6346 := PureSuccessorExactClock.certifyWithin 6346 (exponent 6346/19) 19712 (by decide +kernel)
private theorem row6347 : Tight 6347 := PureSuccessorExactClock.certifyWithin 6347 (exponent 6347/19) 19814 (by decide +kernel)
private theorem row6348 : Tight 6348 := PureSuccessorExactClock.certifyWithin 6348 (exponent 6348/19) 20296 (by decide +kernel)
private theorem row6349 : Tight 6349 := PureSuccessorExactClock.certifyWithin 6349 (exponent 6349/19) 20069 (by decide +kernel)
private theorem row6350 : Tight 6350 := PureSuccessorExactClock.certifyWithin 6350 (exponent 6350/19) 20153 (by decide +kernel)
private theorem row6351 : Tight 6351 := PureSuccessorExactClock.certifyWithin 6351 (exponent 6351/19) 19911 (by decide +kernel)
private theorem row6352 : Tight 6352 := PureSuccessorExactClock.certifyWithin 6352 (exponent 6352/19) 19587 (by decide +kernel)
private theorem row6353 : Tight 6353 := PureSuccessorExactClock.certifyWithin 6353 (exponent 6353/19) 19172 (by decide +kernel)
private theorem row6354 : Tight 6354 := PureSuccessorExactClock.certifyWithin 6354 (exponent 6354/19) 18957 (by decide +kernel)
private theorem row6355 : Tight 6355 := PureSuccessorExactClock.certifyWithin 6355 (exponent 6355/19) 19403 (by decide +kernel)
private theorem row6356 : Tight 6356 := PureSuccessorExactClock.certifyWithin 6356 (exponent 6356/19) 19050 (by decide +kernel)
private theorem row6357 : Tight 6357 := PureSuccessorExactClock.certifyWithin 6357 (exponent 6357/19) 19338 (by decide +kernel)
private theorem row6358 : Tight 6358 := PureSuccessorExactClock.certifyWithin 6358 (exponent 6358/19) 20274 (by decide +kernel)
private theorem row6359 : Tight 6359 := PureSuccessorExactClock.certifyWithin 6359 (exponent 6359/19) 20016 (by decide +kernel)
private theorem row6360 : Tight 6360 := PureSuccessorExactClock.certifyWithin 6360 (exponent 6360/19) 19831 (by decide +kernel)
private theorem row6361 : Tight 6361 := PureSuccessorExactClock.certifyWithin 6361 (exponent 6361/19) 19522 (by decide +kernel)
private theorem row6362 : Tight 6362 := PureSuccessorExactClock.certifyWithin 6362 (exponent 6362/19) 20225 (by decide +kernel)
private theorem row6363 : Tight 6363 := PureSuccessorExactClock.certifyWithin 6363 (exponent 6363/19) 20002 (by decide +kernel)
private theorem row6364 : Tight 6364 := PureSuccessorExactClock.certifyWithin 6364 (exponent 6364/19) 19413 (by decide +kernel)
private theorem row6365 : Tight 6365 := PureSuccessorExactClock.certifyWithin 6365 (exponent 6365/19) 19108 (by decide +kernel)
private theorem row6366 : Tight 6366 := PureSuccessorExactClock.certifyWithin 6366 (exponent 6366/19) 18850 (by decide +kernel)
private theorem row6367 : Tight 6367 := PureSuccessorExactClock.certifyWithin 6367 (exponent 6367/19) 19797 (by decide +kernel)
private theorem row6368 : Tight 6368 := PureSuccessorExactClock.certifyWithin 6368 (exponent 6368/19) 19557 (by decide +kernel)
private theorem row6369 : Tight 6369 := PureSuccessorExactClock.certifyWithin 6369 (exponent 6369/19) 19686 (by decide +kernel)
private theorem row6370 : Tight 6370 := PureSuccessorExactClock.certifyWithin 6370 (exponent 6370/19) 19333 (by decide +kernel)
private theorem row6371 : Tight 6371 := PureSuccessorExactClock.certifyWithin 6371 (exponent 6371/19) 19054 (by decide +kernel)
private theorem row6372 : Tight 6372 := PureSuccessorExactClock.certifyWithin 6372 (exponent 6372/19) 18625 (by decide +kernel)
private theorem row6373 : Tight 6373 := PureSuccessorExactClock.certifyWithin 6373 (exponent 6373/19) 19610 (by decide +kernel)
private theorem row6374 : Tight 6374 := PureSuccessorExactClock.certifyWithin 6374 (exponent 6374/19) 21497 (by decide +kernel)
private theorem row6375 : Tight 6375 := PureSuccessorExactClock.certifyWithin 6375 (exponent 6375/19) 19389 (by decide +kernel)
private theorem row6376 : Tight 6376 := PureSuccessorExactClock.certifyWithin 6376 (exponent 6376/19) 19052 (by decide +kernel)
private theorem row6377 : Tight 6377 := PureSuccessorExactClock.certifyWithin 6377 (exponent 6377/19) 18749 (by decide +kernel)
private theorem row6378 : Tight 6378 := PureSuccessorExactClock.certifyWithin 6378 (exponent 6378/19) 19944 (by decide +kernel)
private theorem row6379 : Tight 6379 := PureSuccessorExactClock.certifyWithin 6379 (exponent 6379/19) 19555 (by decide +kernel)
private theorem row6380 : Tight 6380 := PureSuccessorExactClock.certifyWithin 6380 (exponent 6380/19) 19305 (by decide +kernel)
private theorem row6381 : Tight 6381 := PureSuccessorExactClock.certifyWithin 6381 (exponent 6381/19) 19919 (by decide +kernel)
private theorem row6382 : Tight 6382 := PureSuccessorExactClock.certifyWithin 6382 (exponent 6382/19) 19650 (by decide +kernel)
private theorem row6383 : Tight 6383 := PureSuccessorExactClock.certifyWithin 6383 (exponent 6383/19) 20928 (by decide +kernel)
private theorem row6384 : Tight 6384 := PureSuccessorExactClock.certifyWithin 6384 (exponent 6384/19) 20502 (by decide +kernel)
private theorem row6385 : Tight 6385 := PureSuccessorExactClock.certifyWithin 6385 (exponent 6385/19) 20208 (by decide +kernel)
private theorem row6386 : Tight 6386 := PureSuccessorExactClock.certifyWithin 6386 (exponent 6386/19) 19998 (by decide +kernel)
private theorem row6387 : Tight 6387 := PureSuccessorExactClock.certifyWithin 6387 (exponent 6387/19) 19720 (by decide +kernel)
private theorem row6388 : Tight 6388 := PureSuccessorExactClock.certifyWithin 6388 (exponent 6388/19) 19283 (by decide +kernel)
private theorem row6389 : Tight 6389 := PureSuccessorExactClock.certifyWithin 6389 (exponent 6389/19) 19733 (by decide +kernel)
private theorem row6390 : Tight 6390 := PureSuccessorExactClock.certifyWithin 6390 (exponent 6390/19) 19403 (by decide +kernel)
private theorem row6391 : Tight 6391 := PureSuccessorExactClock.certifyWithin 6391 (exponent 6391/19) 19148 (by decide +kernel)
private theorem row6392 : Tight 6392 := PureSuccessorExactClock.certifyWithin 6392 (exponent 6392/19) 20054 (by decide +kernel)
private theorem row6393 : Tight 6393 := PureSuccessorExactClock.certifyWithin 6393 (exponent 6393/19) 20366 (by decide +kernel)
private theorem row6394 : Tight 6394 := PureSuccessorExactClock.certifyWithin 6394 (exponent 6394/19) 20067 (by decide +kernel)
private theorem row6395 : Tight 6395 := PureSuccessorExactClock.certifyWithin 6395 (exponent 6395/19) 19816 (by decide +kernel)
private theorem row6396 : Tight 6396 := PureSuccessorExactClock.certifyWithin 6396 (exponent 6396/19) 19468 (by decide +kernel)
private theorem row6397 : Tight 6397 := PureSuccessorExactClock.certifyWithin 6397 (exponent 6397/19) 19223 (by decide +kernel)
private theorem row6398 : Tight 6398 := PureSuccessorExactClock.certifyWithin 6398 (exponent 6398/19) 20217 (by decide +kernel)
private theorem row6399 : Tight 6399 := PureSuccessorExactClock.certifyWithin 6399 (exponent 6399/19) 20310 (by decide +kernel)

private theorem bank6272 (i : Fin 64) : Tight (6272+i.val) := by
  fin_cases i
  · exact row6272
  · exact row6273
  · exact row6274
  · exact row6275
  · exact row6276
  · exact row6277
  · exact row6278
  · exact row6279
  · exact row6280
  · exact row6281
  · exact row6282
  · exact row6283
  · exact row6284
  · exact row6285
  · exact row6286
  · exact row6287
  · exact row6288
  · exact row6289
  · exact row6290
  · exact row6291
  · exact row6292
  · exact row6293
  · exact row6294
  · exact row6295
  · exact row6296
  · exact row6297
  · exact row6298
  · exact row6299
  · exact row6300
  · exact row6301
  · exact row6302
  · exact row6303
  · exact row6304
  · exact row6305
  · exact row6306
  · exact row6307
  · exact row6308
  · exact row6309
  · exact row6310
  · exact row6311
  · exact row6312
  · exact row6313
  · exact row6314
  · exact row6315
  · exact row6316
  · exact row6317
  · exact row6318
  · exact row6319
  · exact row6320
  · exact row6321
  · exact row6322
  · exact row6323
  · exact row6324
  · exact row6325
  · exact row6326
  · exact row6327
  · exact row6328
  · exact row6329
  · exact row6330
  · exact row6331
  · exact row6332
  · exact row6333
  · exact row6334
  · exact row6335

private theorem bank6336 (i : Fin 64) : Tight (6336+i.val) := by
  fin_cases i
  · exact row6336
  · exact row6337
  · exact row6338
  · exact row6339
  · exact row6340
  · exact row6341
  · exact row6342
  · exact row6343
  · exact row6344
  · exact row6345
  · exact row6346
  · exact row6347
  · exact row6348
  · exact row6349
  · exact row6350
  · exact row6351
  · exact row6352
  · exact row6353
  · exact row6354
  · exact row6355
  · exact row6356
  · exact row6357
  · exact row6358
  · exact row6359
  · exact row6360
  · exact row6361
  · exact row6362
  · exact row6363
  · exact row6364
  · exact row6365
  · exact row6366
  · exact row6367
  · exact row6368
  · exact row6369
  · exact row6370
  · exact row6371
  · exact row6372
  · exact row6373
  · exact row6374
  · exact row6375
  · exact row6376
  · exact row6377
  · exact row6378
  · exact row6379
  · exact row6380
  · exact row6381
  · exact row6382
  · exact row6383
  · exact row6384
  · exact row6385
  · exact row6386
  · exact row6387
  · exact row6388
  · exact row6389
  · exact row6390
  · exact row6391
  · exact row6392
  · exact row6393
  · exact row6394
  · exact row6395
  · exact row6396
  · exact row6397
  · exact row6398
  · exact row6399

theorem certificates (t : ℕ) (lo : 6272 ≤ t) (hi : t < 6400) : Tight t := by
  by_cases early : t < 6336
  · have cert := bank6272 ⟨t-6272, by omega⟩
    change Tight (6272+(t-6272)) at cert
    rwa [Nat.add_sub_of_le lo] at cert
  have cert := bank6336 ⟨t-6336, by omega⟩
  change Tight (6336+(t-6336)) at cert
  rwa [Nat.add_sub_of_le (by omega : 6336≤t)] at cert

theorem bothRanks (t : ℕ) (lo : 4096 ≤ t) (hi : t < 6400) :
    Paid t ∧ PureConsecutiveUpper.Certified t := by
  by_cases early : t < 6272
  · exact PureSuccessorUpper6144.bothRanks t lo early
  obtain ⟨i, deadline, paid⟩ := certificates t (by omega) hi
  have room : exponent t/19 ≤ exponent t/18 := by omega
  have receipt : Paid t := ⟨i, deadline.trans room, paid⟩
  exact ⟨receipt, PureUpperRankTransfer.original receipt⟩

#print axioms certificates
#print axioms bothRanks
end CollatzConjecture.PureSuccessorUpper6272
