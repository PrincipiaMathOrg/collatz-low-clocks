import Collatz.Community.Ledger.PureConsecutiveUpper

namespace CollatzConjecture.PureUpperAffineEval
open Function PurePackedSteps MixedLateSquare

/-- Evaluate the parity word on its short binary residue. The second probe
recovers its affine slope, so the large input is used only in the final lift. -/
def fast (n x : ℕ) : ℕ :=
  let d := 2^(8*n)
  let r := x%d
  let y := steps n r
  let z := steps n (r+d)
  y+(z-y)*(x/d)

theorem fast_eq (n x : ℕ) : fast n x=steps n x := by
  let d := (2:ℕ)^(8*n)
  let r := x%d
  let q := x/d
  have split : r+d*q=x := Nat.mod_add_div x d
  have shift (v : ℕ) :
      steps n (r+d*v)=steps n r+shortcutSlope (8*n) r*v := by
    rw [steps_eq,show d=(2:ℕ)^(8*n) by rfl,shortcutIterate_add_pow,←steps_eq]
  have one : steps n (r+d)=steps n r+shortcutSlope (8*n) r := by
    simpa only [Nat.mul_one] using shift 1
  change steps n r+(steps n (r+d)-steps n r)*q=steps n x
  rw [one,Nat.add_sub_cancel_left,←shift,split]

def test (t p j : ℕ) : Bool :=
  let u := 3^(7*MixedLateSquare.grade t+6)-17
  decide (15*(8*p)≤exponent t ∧ 9*(8*j)≤exponent t ∧
    196609*fast p u<81000*source t ∧
    PureOriginalClassLift.fee*fast j u<81000*source t)

theorem certify (t p j : ℕ) (h : test t p j=true) :
    PureConsecutiveUpper.Certified t := by
  apply PureConsecutiveUpper.certify t p j
  unfold test at h
  unfold PureConsecutiveUpper.test
  simpa only [fast_eq] using h

#print axioms fast_eq
#print axioms certify
end CollatzConjecture.PureUpperAffineEval

namespace CollatzConjecture.PureConsecutiveUpper1344
open PureConsecutiveUpper
set_option exponentiation.threshold 220000
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

private theorem row1344 : Certified 1344 := PureUpperAffineEval.certify 1344 459 512 (by decide +kernel)
private theorem row1345 : Certified 1345 := PureUpperAffineEval.certify 1345 444 500 (by decide +kernel)
private theorem row1346 : Certified 1346 := PureUpperAffineEval.certify 1346 493 552 (by decide +kernel)
private theorem row1347 : Certified 1347 := PureUpperAffineEval.certify 1347 493 547 (by decide +kernel)
private theorem row1348 : Certified 1348 := PureUpperAffineEval.certify 1348 448 497 (by decide +kernel)
private theorem row1349 : Certified 1349 := PureUpperAffineEval.certify 1349 457 498 (by decide +kernel)
private theorem row1350 : Certified 1350 := PureUpperAffineEval.certify 1350 474 519 (by decide +kernel)
private theorem row1351 : Certified 1351 := PureUpperAffineEval.certify 1351 513 576 (by decide +kernel)
private theorem row1352 : Certified 1352 := PureUpperAffineEval.certify 1352 469 532 (by decide +kernel)
private theorem row1353 : Certified 1353 := PureUpperAffineEval.certify 1353 497 554 (by decide +kernel)
private theorem row1354 : Certified 1354 := PureUpperAffineEval.certify 1354 470 524 (by decide +kernel)
private theorem row1355 : Certified 1355 := PureUpperAffineEval.certify 1355 470 553 (by decide +kernel)
private theorem row1356 : Certified 1356 := PureUpperAffineEval.certify 1356 461 523 (by decide +kernel)
private theorem row1357 : Certified 1357 := PureUpperAffineEval.certify 1357 429 475 (by decide +kernel)
private theorem row1358 : Certified 1358 := PureUpperAffineEval.certify 1358 417 475 (by decide +kernel)
private theorem row1359 : Certified 1359 := PureUpperAffineEval.certify 1359 444 514 (by decide +kernel)
private theorem row1360 : Certified 1360 := PureUpperAffineEval.certify 1360 480 543 (by decide +kernel)
private theorem row1361 : Certified 1361 := PureUpperAffineEval.certify 1361 477 521 (by decide +kernel)
private theorem row1362 : Certified 1362 := PureUpperAffineEval.certify 1362 440 505 (by decide +kernel)
private theorem row1363 : Certified 1363 := PureUpperAffineEval.certify 1363 497 542 (by decide +kernel)
private theorem row1364 : Certified 1364 := PureUpperAffineEval.certify 1364 481 551 (by decide +kernel)
private theorem row1365 : Certified 1365 := PureUpperAffineEval.certify 1365 484 544 (by decide +kernel)
private theorem row1366 : Certified 1366 := PureUpperAffineEval.certify 1366 478 532 (by decide +kernel)
private theorem row1367 : Certified 1367 := PureUpperAffineEval.certify 1367 476 522 (by decide +kernel)
private theorem row1368 : Certified 1368 := PureUpperAffineEval.certify 1368 480 521 (by decide +kernel)
private theorem row1369 : Certified 1369 := PureUpperAffineEval.certify 1369 491 529 (by decide +kernel)
private theorem row1370 : Certified 1370 := PureUpperAffineEval.certify 1370 534 571 (by decide +kernel)
private theorem row1371 : Certified 1371 := PureUpperAffineEval.certify 1371 491 542 (by decide +kernel)
private theorem row1372 : Certified 1372 := PureUpperAffineEval.certify 1372 505 562 (by decide +kernel)
private theorem row1373 : Certified 1373 := PureUpperAffineEval.certify 1373 486 570 (by decide +kernel)
private theorem row1374 : Certified 1374 := PureUpperAffineEval.certify 1374 459 521 (by decide +kernel)
private theorem row1375 : Certified 1375 := PureUpperAffineEval.certify 1375 447 499 (by decide +kernel)
private theorem row1376 : Certified 1376 := PureUpperAffineEval.certify 1376 402 456 (by decide +kernel)
private theorem row1377 : Certified 1377 := PureUpperAffineEval.certify 1377 473 525 (by decide +kernel)
private theorem row1378 : Certified 1378 := PureUpperAffineEval.certify 1378 489 535 (by decide +kernel)
private theorem row1379 : Certified 1379 := PureUpperAffineEval.certify 1379 505 546 (by decide +kernel)
private theorem row1380 : Certified 1380 := PureUpperAffineEval.certify 1380 495 557 (by decide +kernel)
private theorem row1381 : Certified 1381 := PureUpperAffineEval.certify 1381 552 627 (by decide +kernel)
private theorem row1382 : Certified 1382 := PureUpperAffineEval.certify 1382 512 568 (by decide +kernel)
private theorem row1383 : Certified 1383 := PureUpperAffineEval.certify 1383 470 517 (by decide +kernel)
private theorem row1384 : Certified 1384 := PureUpperAffineEval.certify 1384 496 544 (by decide +kernel)
private theorem row1385 : Certified 1385 := PureUpperAffineEval.certify 1385 485 538 (by decide +kernel)
private theorem row1386 : Certified 1386 := PureUpperAffineEval.certify 1386 469 519 (by decide +kernel)
private theorem row1387 : Certified 1387 := PureUpperAffineEval.certify 1387 456 519 (by decide +kernel)
private theorem row1388 : Certified 1388 := PureUpperAffineEval.certify 1388 465 499 (by decide +kernel)
private theorem row1389 : Certified 1389 := PureUpperAffineEval.certify 1389 471 531 (by decide +kernel)
private theorem row1390 : Certified 1390 := PureUpperAffineEval.certify 1390 488 531 (by decide +kernel)
private theorem row1391 : Certified 1391 := PureUpperAffineEval.certify 1391 509 561 (by decide +kernel)
private theorem row1392 : Certified 1392 := PureUpperAffineEval.certify 1392 481 521 (by decide +kernel)
private theorem row1393 : Certified 1393 := PureUpperAffineEval.certify 1393 435 494 (by decide +kernel)
private theorem row1394 : Certified 1394 := PureUpperAffineEval.certify 1394 456 506 (by decide +kernel)
private theorem row1395 : Certified 1395 := PureUpperAffineEval.certify 1395 528 569 (by decide +kernel)
private theorem row1396 : Certified 1396 := PureUpperAffineEval.certify 1396 485 535 (by decide +kernel)
private theorem row1397 : Certified 1397 := PureUpperAffineEval.certify 1397 529 575 (by decide +kernel)
private theorem row1398 : Certified 1398 := PureUpperAffineEval.certify 1398 482 546 (by decide +kernel)
private theorem row1399 : Certified 1399 := PureUpperAffineEval.certify 1399 504 564 (by decide +kernel)
private theorem row1400 : Certified 1400 := PureUpperAffineEval.certify 1400 512 573 (by decide +kernel)
private theorem row1401 : Certified 1401 := PureUpperAffineEval.certify 1401 465 505 (by decide +kernel)
private theorem row1402 : Certified 1402 := PureUpperAffineEval.certify 1402 442 490 (by decide +kernel)
private theorem row1403 : Certified 1403 := PureUpperAffineEval.certify 1403 492 543 (by decide +kernel)
private theorem row1404 : Certified 1404 := PureUpperAffineEval.certify 1404 528 583 (by decide +kernel)
private theorem row1405 : Certified 1405 := PureUpperAffineEval.certify 1405 542 591 (by decide +kernel)
private theorem row1406 : Certified 1406 := PureUpperAffineEval.certify 1406 496 554 (by decide +kernel)
private theorem row1407 : Certified 1407 := PureUpperAffineEval.certify 1407 469 516 (by decide +kernel)

private theorem group1344 (i : Fin 64) : Certified (1344+i.val) := by
  fin_cases i
  · exact row1344
  · exact row1345
  · exact row1346
  · exact row1347
  · exact row1348
  · exact row1349
  · exact row1350
  · exact row1351
  · exact row1352
  · exact row1353
  · exact row1354
  · exact row1355
  · exact row1356
  · exact row1357
  · exact row1358
  · exact row1359
  · exact row1360
  · exact row1361
  · exact row1362
  · exact row1363
  · exact row1364
  · exact row1365
  · exact row1366
  · exact row1367
  · exact row1368
  · exact row1369
  · exact row1370
  · exact row1371
  · exact row1372
  · exact row1373
  · exact row1374
  · exact row1375
  · exact row1376
  · exact row1377
  · exact row1378
  · exact row1379
  · exact row1380
  · exact row1381
  · exact row1382
  · exact row1383
  · exact row1384
  · exact row1385
  · exact row1386
  · exact row1387
  · exact row1388
  · exact row1389
  · exact row1390
  · exact row1391
  · exact row1392
  · exact row1393
  · exact row1394
  · exact row1395
  · exact row1396
  · exact row1397
  · exact row1398
  · exact row1399
  · exact row1400
  · exact row1401
  · exact row1402
  · exact row1403
  · exact row1404
  · exact row1405
  · exact row1406
  · exact row1407

private theorem row1408 : Certified 1408 := PureUpperAffineEval.certify 1408 432 479 (by decide +kernel)
private theorem row1409 : Certified 1409 := PureUpperAffineEval.certify 1409 487 541 (by decide +kernel)
private theorem row1410 : Certified 1410 := PureUpperAffineEval.certify 1410 443 502 (by decide +kernel)
private theorem row1411 : Certified 1411 := PureUpperAffineEval.certify 1411 415 456 (by decide +kernel)
private theorem row1412 : Certified 1412 := PureUpperAffineEval.certify 1412 530 592 (by decide +kernel)
private theorem row1413 : Certified 1413 := PureUpperAffineEval.certify 1413 495 546 (by decide +kernel)
private theorem row1414 : Certified 1414 := PureUpperAffineEval.certify 1414 434 488 (by decide +kernel)
private theorem row1415 : Certified 1415 := PureUpperAffineEval.certify 1415 453 503 (by decide +kernel)
private theorem row1416 : Certified 1416 := PureUpperAffineEval.certify 1416 495 557 (by decide +kernel)
private theorem row1417 : Certified 1417 := PureUpperAffineEval.certify 1417 520 598 (by decide +kernel)
private theorem row1418 : Certified 1418 := PureUpperAffineEval.certify 1418 485 544 (by decide +kernel)
private theorem row1419 : Certified 1419 := PureUpperAffineEval.certify 1419 459 531 (by decide +kernel)
private theorem row1420 : Certified 1420 := PureUpperAffineEval.certify 1420 572 649 (by decide +kernel)
private theorem row1421 : Certified 1421 := PureUpperAffineEval.certify 1421 530 594 (by decide +kernel)
private theorem row1422 : Certified 1422 := PureUpperAffineEval.certify 1422 532 583 (by decide +kernel)
private theorem row1423 : Certified 1423 := PureUpperAffineEval.certify 1423 478 538 (by decide +kernel)
private theorem row1424 : Certified 1424 := PureUpperAffineEval.certify 1424 445 497 (by decide +kernel)
private theorem row1425 : Certified 1425 := PureUpperAffineEval.certify 1425 477 528 (by decide +kernel)
private theorem row1426 : Certified 1426 := PureUpperAffineEval.certify 1426 468 539 (by decide +kernel)
private theorem row1427 : Certified 1427 := PureUpperAffineEval.certify 1427 539 589 (by decide +kernel)
private theorem row1428 : Certified 1428 := PureUpperAffineEval.certify 1428 493 558 (by decide +kernel)
private theorem row1429 : Certified 1429 := PureUpperAffineEval.certify 1429 458 510 (by decide +kernel)
private theorem row1430 : Certified 1430 := PureUpperAffineEval.certify 1430 477 535 (by decide +kernel)
private theorem row1431 : Certified 1431 := PureUpperAffineEval.certify 1431 495 540 (by decide +kernel)
private theorem row1432 : Certified 1432 := PureUpperAffineEval.certify 1432 526 600 (by decide +kernel)
private theorem row1433 : Certified 1433 := PureUpperAffineEval.certify 1433 481 561 (by decide +kernel)
private theorem row1434 : Certified 1434 := PureUpperAffineEval.certify 1434 506 557 (by decide +kernel)
private theorem row1435 : Certified 1435 := PureUpperAffineEval.certify 1435 475 521 (by decide +kernel)
private theorem row1436 : Certified 1436 := PureUpperAffineEval.certify 1436 521 576 (by decide +kernel)
private theorem row1437 : Certified 1437 := PureUpperAffineEval.certify 1437 507 559 (by decide +kernel)
private theorem row1438 : Certified 1438 := PureUpperAffineEval.certify 1438 477 517 (by decide +kernel)
private theorem row1439 : Certified 1439 := PureUpperAffineEval.certify 1439 510 586 (by decide +kernel)
private theorem row1440 : Certified 1440 := PureUpperAffineEval.certify 1440 475 533 (by decide +kernel)
private theorem row1441 : Certified 1441 := PureUpperAffineEval.certify 1441 467 523 (by decide +kernel)
private theorem row1442 : Certified 1442 := PureUpperAffineEval.certify 1442 475 527 (by decide +kernel)
private theorem row1443 : Certified 1443 := PureUpperAffineEval.certify 1443 531 586 (by decide +kernel)
private theorem row1444 : Certified 1444 := PureUpperAffineEval.certify 1444 494 542 (by decide +kernel)
private theorem row1445 : Certified 1445 := PureUpperAffineEval.certify 1445 490 554 (by decide +kernel)
private theorem row1446 : Certified 1446 := PureUpperAffineEval.certify 1446 519 570 (by decide +kernel)
private theorem row1447 : Certified 1447 := PureUpperAffineEval.certify 1447 498 573 (by decide +kernel)
private theorem row1448 : Certified 1448 := PureUpperAffineEval.certify 1448 475 528 (by decide +kernel)
private theorem row1449 : Certified 1449 := PureUpperAffineEval.certify 1449 460 502 (by decide +kernel)
private theorem row1450 : Certified 1450 := PureUpperAffineEval.certify 1450 497 565 (by decide +kernel)
private theorem row1451 : Certified 1451 := PureUpperAffineEval.certify 1451 465 518 (by decide +kernel)
private theorem row1452 : Certified 1452 := PureUpperAffineEval.certify 1452 525 620 (by decide +kernel)
private theorem row1453 : Certified 1453 := PureUpperAffineEval.certify 1453 562 608 (by decide +kernel)
private theorem row1454 : Certified 1454 := PureUpperAffineEval.certify 1454 520 585 (by decide +kernel)
private theorem row1455 : Certified 1455 := PureUpperAffineEval.certify 1455 523 590 (by decide +kernel)
private theorem row1456 : Certified 1456 := PureUpperAffineEval.certify 1456 506 557 (by decide +kernel)
private theorem row1457 : Certified 1457 := PureUpperAffineEval.certify 1457 578 620 (by decide +kernel)
private theorem row1458 : Certified 1458 := PureUpperAffineEval.certify 1458 520 591 (by decide +kernel)
private theorem row1459 : Certified 1459 := PureUpperAffineEval.certify 1459 480 545 (by decide +kernel)
private theorem row1460 : Certified 1460 := PureUpperAffineEval.certify 1460 469 537 (by decide +kernel)
private theorem row1461 : Certified 1461 := PureUpperAffineEval.certify 1461 538 607 (by decide +kernel)
private theorem row1462 : Certified 1462 := PureUpperAffineEval.certify 1462 545 602 (by decide +kernel)
private theorem row1463 : Certified 1463 := PureUpperAffineEval.certify 1463 507 555 (by decide +kernel)
private theorem row1464 : Certified 1464 := PureUpperAffineEval.certify 1464 539 606 (by decide +kernel)
private theorem row1465 : Certified 1465 := PureUpperAffineEval.certify 1465 514 557 (by decide +kernel)
private theorem row1466 : Certified 1466 := PureUpperAffineEval.certify 1466 518 596 (by decide +kernel)
private theorem row1467 : Certified 1467 := PureUpperAffineEval.certify 1467 557 627 (by decide +kernel)
private theorem row1468 : Certified 1468 := PureUpperAffineEval.certify 1468 554 621 (by decide +kernel)
private theorem row1469 : Certified 1469 := PureUpperAffineEval.certify 1469 556 618 (by decide +kernel)
private theorem row1470 : Certified 1470 := PureUpperAffineEval.certify 1470 487 529 (by decide +kernel)
private theorem row1471 : Certified 1471 := PureUpperAffineEval.certify 1471 564 619 (by decide +kernel)

private theorem group1408 (i : Fin 64) : Certified (1408+i.val) := by
  fin_cases i
  · exact row1408
  · exact row1409
  · exact row1410
  · exact row1411
  · exact row1412
  · exact row1413
  · exact row1414
  · exact row1415
  · exact row1416
  · exact row1417
  · exact row1418
  · exact row1419
  · exact row1420
  · exact row1421
  · exact row1422
  · exact row1423
  · exact row1424
  · exact row1425
  · exact row1426
  · exact row1427
  · exact row1428
  · exact row1429
  · exact row1430
  · exact row1431
  · exact row1432
  · exact row1433
  · exact row1434
  · exact row1435
  · exact row1436
  · exact row1437
  · exact row1438
  · exact row1439
  · exact row1440
  · exact row1441
  · exact row1442
  · exact row1443
  · exact row1444
  · exact row1445
  · exact row1446
  · exact row1447
  · exact row1448
  · exact row1449
  · exact row1450
  · exact row1451
  · exact row1452
  · exact row1453
  · exact row1454
  · exact row1455
  · exact row1456
  · exact row1457
  · exact row1458
  · exact row1459
  · exact row1460
  · exact row1461
  · exact row1462
  · exact row1463
  · exact row1464
  · exact row1465
  · exact row1466
  · exact row1467
  · exact row1468
  · exact row1469
  · exact row1470
  · exact row1471

theorem certificates (t : ℕ) (lo : 1344≤t) (hi : t<1472) : Certified t := by
  by_cases part1344 : t<1408
  · have h := group1344 ⟨t-1344,by omega⟩
    change Certified (1344+(t-1344)) at h
    rwa [Nat.add_sub_of_le (by omega : 1344≤t)] at h
  have h := group1408 ⟨t-1408,by omega⟩
  change Certified (1408+(t-1408)) at h
  rwa [Nat.add_sub_of_le (by omega : 1408≤t)] at h

#print axioms certificates
end CollatzConjecture.PureConsecutiveUpper1344
