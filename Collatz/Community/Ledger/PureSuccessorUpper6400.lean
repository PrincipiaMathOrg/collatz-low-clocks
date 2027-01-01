import Collatz.Community.Ledger.PureSuccessorUpper6272
import Collatz.Community.Ledger.PureSuccessorExactClock

namespace CollatzConjecture.PureSuccessorUpper6400
open PureSuccessorUpper4096 (Paid)
open MixedLateSquare

abbrev Tight (t : ℕ) := PureSuccessorExactClock.Receipt t (exponent t/20)

set_option exponentiation.threshold 430000
set_option maxRecDepth 190000
set_option maxHeartbeats 24000000


private theorem row6400 : Tight 6400 := PureSuccessorExactClock.certifyWithin 6400 (exponent 6400/20) 20003 (by decide +kernel)
private theorem row6401 : Tight 6401 := PureSuccessorExactClock.certifyWithin 6401 (exponent 6401/20) 19921 (by decide +kernel)
private theorem row6402 : Tight 6402 := PureSuccessorExactClock.certifyWithin 6402 (exponent 6402/20) 20562 (by decide +kernel)
private theorem row6403 : Tight 6403 := PureSuccessorExactClock.certifyWithin 6403 (exponent 6403/20) 20187 (by decide +kernel)
private theorem row6404 : Tight 6404 := PureSuccessorExactClock.certifyWithin 6404 (exponent 6404/20) 19751 (by decide +kernel)
private theorem row6405 : Tight 6405 := PureSuccessorExactClock.certifyWithin 6405 (exponent 6405/20) 19397 (by decide +kernel)
private theorem row6406 : Tight 6406 := PureSuccessorExactClock.certifyWithin 6406 (exponent 6406/20) 20385 (by decide +kernel)
private theorem row6407 : Tight 6407 := PureSuccessorExactClock.certifyWithin 6407 (exponent 6407/20) 20019 (by decide +kernel)
private theorem row6408 : Tight 6408 := PureSuccessorExactClock.certifyWithin 6408 (exponent 6408/20) 20115 (by decide +kernel)
private theorem row6409 : Tight 6409 := PureSuccessorExactClock.certifyWithin 6409 (exponent 6409/20) 19900 (by decide +kernel)
private theorem row6410 : Tight 6410 := PureSuccessorExactClock.certifyWithin 6410 (exponent 6410/20) 19488 (by decide +kernel)
private theorem row6411 : Tight 6411 := PureSuccessorExactClock.certifyWithin 6411 (exponent 6411/20) 19261 (by decide +kernel)
private theorem row6412 : Tight 6412 := PureSuccessorExactClock.certifyWithin 6412 (exponent 6412/20) 19014 (by decide +kernel)
private theorem row6413 : Tight 6413 := PureSuccessorExactClock.certifyWithin 6413 (exponent 6413/20) 20303 (by decide +kernel)
private theorem row6414 : Tight 6414 := PureSuccessorExactClock.certifyWithin 6414 (exponent 6414/20) 19922 (by decide +kernel)
private theorem row6415 : Tight 6415 := PureSuccessorExactClock.certifyWithin 6415 (exponent 6415/20) 19599 (by decide +kernel)
private theorem row6416 : Tight 6416 := PureSuccessorExactClock.certifyWithin 6416 (exponent 6416/20) 19259 (by decide +kernel)
private theorem row6417 : Tight 6417 := PureSuccessorExactClock.certifyWithin 6417 (exponent 6417/20) 18957 (by decide +kernel)
private theorem row6418 : Tight 6418 := PureSuccessorExactClock.certifyWithin 6418 (exponent 6418/20) 20129 (by decide +kernel)
private theorem row6419 : Tight 6419 := PureSuccessorExactClock.certifyWithin 6419 (exponent 6419/20) 19806 (by decide +kernel)
private theorem row6420 : Tight 6420 := PureSuccessorExactClock.certifyWithin 6420 (exponent 6420/20) 21073 (by decide +kernel)
private theorem row6421 : Tight 6421 := PureSuccessorExactClock.certifyWithin 6421 (exponent 6421/20) 20810 (by decide +kernel)
private theorem row6422 : Tight 6422 := PureSuccessorExactClock.certifyWithin 6422 (exponent 6422/20) 20435 (by decide +kernel)
private theorem row6423 : Tight 6423 := PureSuccessorExactClock.certifyWithin 6423 (exponent 6423/20) 20128 (by decide +kernel)
private theorem row6424 : Tight 6424 := PureSuccessorExactClock.certifyWithin 6424 (exponent 6424/20) 20459 (by decide +kernel)
private theorem row6425 : Tight 6425 := PureSuccessorExactClock.certifyWithin 6425 (exponent 6425/20) 20206 (by decide +kernel)
private theorem row6426 : Tight 6426 := PureSuccessorExactClock.certifyWithin 6426 (exponent 6426/20) 20713 (by decide +kernel)
private theorem row6427 : Tight 6427 := PureSuccessorExactClock.certifyWithin 6427 (exponent 6427/20) 20398 (by decide +kernel)
private theorem row6428 : Tight 6428 := PureSuccessorExactClock.certifyWithin 6428 (exponent 6428/20) 19982 (by decide +kernel)
private theorem row6429 : Tight 6429 := PureSuccessorExactClock.certifyWithin 6429 (exponent 6429/20) 20816 (by decide +kernel)
private theorem row6430 : Tight 6430 := PureSuccessorExactClock.certifyWithin 6430 (exponent 6430/20) 19463 (by decide +kernel)
private theorem row6431 : Tight 6431 := PureSuccessorExactClock.certifyWithin 6431 (exponent 6431/20) 19139 (by decide +kernel)
private theorem row6432 : Tight 6432 := PureSuccessorExactClock.certifyWithin 6432 (exponent 6432/20) 20263 (by decide +kernel)
private theorem row6433 : Tight 6433 := PureSuccessorExactClock.certifyWithin 6433 (exponent 6433/20) 20422 (by decide +kernel)
private theorem row6434 : Tight 6434 := PureSuccessorExactClock.certifyWithin 6434 (exponent 6434/20) 20155 (by decide +kernel)
private theorem row6435 : Tight 6435 := PureSuccessorExactClock.certifyWithin 6435 (exponent 6435/20) 19764 (by decide +kernel)
private theorem row6436 : Tight 6436 := PureSuccessorExactClock.certifyWithin 6436 (exponent 6436/20) 19383 (by decide +kernel)
private theorem row6437 : Tight 6437 := PureSuccessorExactClock.certifyWithin 6437 (exponent 6437/20) 20315 (by decide +kernel)
private theorem row6438 : Tight 6438 := PureSuccessorExactClock.certifyWithin 6438 (exponent 6438/20) 19907 (by decide +kernel)
private theorem row6439 : Tight 6439 := PureSuccessorExactClock.certifyWithin 6439 (exponent 6439/20) 19870 (by decide +kernel)
private theorem row6440 : Tight 6440 := PureSuccessorExactClock.certifyWithin 6440 (exponent 6440/20) 21022 (by decide +kernel)
private theorem row6441 : Tight 6441 := PureSuccessorExactClock.certifyWithin 6441 (exponent 6441/20) 20765 (by decide +kernel)
private theorem row6442 : Tight 6442 := PureSuccessorExactClock.certifyWithin 6442 (exponent 6442/20) 20401 (by decide +kernel)
private theorem row6443 : Tight 6443 := PureSuccessorExactClock.certifyWithin 6443 (exponent 6443/20) 20140 (by decide +kernel)
private theorem row6444 : Tight 6444 := PureSuccessorExactClock.certifyWithin 6444 (exponent 6444/20) 20532 (by decide +kernel)
private theorem row6445 : Tight 6445 := PureSuccessorExactClock.certifyWithin 6445 (exponent 6445/20) 20274 (by decide +kernel)
private theorem row6446 : Tight 6446 := PureSuccessorExactClock.certifyWithin 6446 (exponent 6446/20) 19970 (by decide +kernel)
private theorem row6447 : Tight 6447 := PureSuccessorExactClock.certifyWithin 6447 (exponent 6447/20) 19571 (by decide +kernel)
private theorem row6448 : Tight 6448 := PureSuccessorExactClock.certifyWithin 6448 (exponent 6448/20) 19984 (by decide +kernel)
private theorem row6449 : Tight 6449 := PureSuccessorExactClock.certifyWithin 6449 (exponent 6449/20) 19660 (by decide +kernel)
private theorem row6450 : Tight 6450 := PureSuccessorExactClock.certifyWithin 6450 (exponent 6450/20) 19239 (by decide +kernel)
private theorem row6451 : Tight 6451 := PureSuccessorExactClock.certifyWithin 6451 (exponent 6451/20) 20585 (by decide +kernel)
private theorem row6452 : Tight 6452 := PureSuccessorExactClock.certifyWithin 6452 (exponent 6452/20) 20257 (by decide +kernel)
private theorem row6453 : Tight 6453 := PureSuccessorExactClock.certifyWithin 6453 (exponent 6453/20) 19984 (by decide +kernel)
private theorem row6454 : Tight 6454 := PureSuccessorExactClock.certifyWithin 6454 (exponent 6454/20) 19521 (by decide +kernel)
private theorem row6455 : Tight 6455 := PureSuccessorExactClock.certifyWithin 6455 (exponent 6455/20) 19124 (by decide +kernel)
private theorem row6456 : Tight 6456 := PureSuccessorExactClock.certifyWithin 6456 (exponent 6456/20) 20537 (by decide +kernel)
private theorem row6457 : Tight 6457 := PureSuccessorExactClock.certifyWithin 6457 (exponent 6457/20) 20168 (by decide +kernel)
private theorem row6458 : Tight 6458 := PureSuccessorExactClock.certifyWithin 6458 (exponent 6458/20) 20549 (by decide +kernel)
private theorem row6459 : Tight 6459 := PureSuccessorExactClock.certifyWithin 6459 (exponent 6459/20) 19573 (by decide +kernel)
private theorem row6460 : Tight 6460 := PureSuccessorExactClock.certifyWithin 6460 (exponent 6460/20) 19864 (by decide +kernel)
private theorem row6461 : Tight 6461 := PureSuccessorExactClock.certifyWithin 6461 (exponent 6461/20) 20603 (by decide +kernel)
private theorem row6462 : Tight 6462 := PureSuccessorExactClock.certifyWithin 6462 (exponent 6462/20) 20803 (by decide +kernel)
private theorem row6463 : Tight 6463 := PureSuccessorExactClock.certifyWithin 6463 (exponent 6463/20) 20002 (by decide +kernel)
private theorem row6464 : Tight 6464 := PureSuccessorExactClock.certifyWithin 6464 (exponent 6464/20) 20137 (by decide +kernel)
private theorem row6465 : Tight 6465 := PureSuccessorExactClock.certifyWithin 6465 (exponent 6465/20) 19819 (by decide +kernel)
private theorem row6466 : Tight 6466 := PureSuccessorExactClock.certifyWithin 6466 (exponent 6466/20) 19417 (by decide +kernel)
private theorem row6467 : Tight 6467 := PureSuccessorExactClock.certifyWithin 6467 (exponent 6467/20) 20053 (by decide +kernel)
private theorem row6468 : Tight 6468 := PureSuccessorExactClock.certifyWithin 6468 (exponent 6468/20) 20756 (by decide +kernel)
private theorem row6469 : Tight 6469 := PureSuccessorExactClock.certifyWithin 6469 (exponent 6469/20) 20422 (by decide +kernel)
private theorem row6470 : Tight 6470 := PureSuccessorExactClock.certifyWithin 6470 (exponent 6470/20) 20020 (by decide +kernel)
private theorem row6471 : Tight 6471 := PureSuccessorExactClock.certifyWithin 6471 (exponent 6471/20) 20221 (by decide +kernel)
private theorem row6472 : Tight 6472 := PureSuccessorExactClock.certifyWithin 6472 (exponent 6472/20) 19977 (by decide +kernel)
private theorem row6473 : Tight 6473 := PureSuccessorExactClock.certifyWithin 6473 (exponent 6473/20) 19700 (by decide +kernel)
private theorem row6474 : Tight 6474 := PureSuccessorExactClock.certifyWithin 6474 (exponent 6474/20) 20642 (by decide +kernel)
private theorem row6475 : Tight 6475 := PureSuccessorExactClock.certifyWithin 6475 (exponent 6475/20) 21185 (by decide +kernel)
private theorem row6476 : Tight 6476 := PureSuccessorExactClock.certifyWithin 6476 (exponent 6476/20) 19865 (by decide +kernel)
private theorem row6477 : Tight 6477 := PureSuccessorExactClock.certifyWithin 6477 (exponent 6477/20) 21002 (by decide +kernel)
private theorem row6478 : Tight 6478 := PureSuccessorExactClock.certifyWithin 6478 (exponent 6478/20) 20648 (by decide +kernel)
private theorem row6479 : Tight 6479 := PureSuccessorExactClock.certifyWithin 6479 (exponent 6479/20) 20395 (by decide +kernel)
private theorem row6480 : Tight 6480 := PureSuccessorExactClock.certifyWithin 6480 (exponent 6480/20) 20094 (by decide +kernel)
private theorem row6481 : Tight 6481 := PureSuccessorExactClock.certifyWithin 6481 (exponent 6481/20) 19689 (by decide +kernel)
private theorem row6482 : Tight 6482 := PureSuccessorExactClock.certifyWithin 6482 (exponent 6482/20) 19447 (by decide +kernel)
private theorem row6483 : Tight 6483 := PureSuccessorExactClock.certifyWithin 6483 (exponent 6483/20) 21014 (by decide +kernel)
private theorem row6484 : Tight 6484 := PureSuccessorExactClock.certifyWithin 6484 (exponent 6484/20) 21066 (by decide +kernel)
private theorem row6485 : Tight 6485 := PureSuccessorExactClock.certifyWithin 6485 (exponent 6485/20) 20796 (by decide +kernel)
private theorem row6486 : Tight 6486 := PureSuccessorExactClock.certifyWithin 6486 (exponent 6486/20) 20416 (by decide +kernel)
private theorem row6487 : Tight 6487 := PureSuccessorExactClock.certifyWithin 6487 (exponent 6487/20) 20166 (by decide +kernel)
private theorem row6488 : Tight 6488 := PureSuccessorExactClock.certifyWithin 6488 (exponent 6488/20) 20917 (by decide +kernel)
private theorem row6489 : Tight 6489 := PureSuccessorExactClock.certifyWithin 6489 (exponent 6489/20) 20481 (by decide +kernel)
private theorem row6490 : Tight 6490 := PureSuccessorExactClock.certifyWithin 6490 (exponent 6490/20) 20011 (by decide +kernel)
private theorem row6491 : Tight 6491 := PureSuccessorExactClock.certifyWithin 6491 (exponent 6491/20) 19953 (by decide +kernel)
private theorem row6492 : Tight 6492 := PureSuccessorExactClock.certifyWithin 6492 (exponent 6492/20) 19606 (by decide +kernel)
private theorem row6493 : Tight 6493 := PureSuccessorExactClock.certifyWithin 6493 (exponent 6493/20) 19317 (by decide +kernel)
private theorem row6494 : Tight 6494 := PureSuccessorExactClock.certifyWithin 6494 (exponent 6494/20) 19883 (by decide +kernel)
private theorem row6495 : Tight 6495 := PureSuccessorExactClock.certifyWithin 6495 (exponent 6495/20) 19616 (by decide +kernel)
private theorem row6496 : Tight 6496 := PureSuccessorExactClock.certifyWithin 6496 (exponent 6496/20) 19425 (by decide +kernel)
private theorem row6497 : Tight 6497 := PureSuccessorExactClock.certifyWithin 6497 (exponent 6497/20) 20303 (by decide +kernel)
private theorem row6498 : Tight 6498 := PureSuccessorExactClock.certifyWithin 6498 (exponent 6498/20) 20794 (by decide +kernel)
private theorem row6499 : Tight 6499 := PureSuccessorExactClock.certifyWithin 6499 (exponent 6499/20) 20444 (by decide +kernel)
private theorem row6500 : Tight 6500 := PureSuccessorExactClock.certifyWithin 6500 (exponent 6500/20) 20646 (by decide +kernel)
private theorem row6501 : Tight 6501 := PureSuccessorExactClock.certifyWithin 6501 (exponent 6501/20) 20382 (by decide +kernel)
private theorem row6502 : Tight 6502 := PureSuccessorExactClock.certifyWithin 6502 (exponent 6502/20) 20875 (by decide +kernel)
private theorem row6503 : Tight 6503 := PureSuccessorExactClock.certifyWithin 6503 (exponent 6503/20) 20457 (by decide +kernel)
private theorem row6504 : Tight 6504 := PureSuccessorExactClock.certifyWithin 6504 (exponent 6504/20) 20093 (by decide +kernel)
private theorem row6505 : Tight 6505 := PureSuccessorExactClock.certifyWithin 6505 (exponent 6505/20) 20200 (by decide +kernel)
private theorem row6506 : Tight 6506 := PureSuccessorExactClock.certifyWithin 6506 (exponent 6506/20) 21011 (by decide +kernel)
private theorem row6507 : Tight 6507 := PureSuccessorExactClock.certifyWithin 6507 (exponent 6507/20) 20694 (by decide +kernel)
private theorem row6508 : Tight 6508 := PureSuccessorExactClock.certifyWithin 6508 (exponent 6508/20) 20351 (by decide +kernel)
private theorem row6509 : Tight 6509 := PureSuccessorExactClock.certifyWithin 6509 (exponent 6509/20) 20551 (by decide +kernel)
private theorem row6510 : Tight 6510 := PureSuccessorExactClock.certifyWithin 6510 (exponent 6510/20) 20235 (by decide +kernel)
private theorem row6511 : Tight 6511 := PureSuccessorExactClock.certifyWithin 6511 (exponent 6511/20) 19782 (by decide +kernel)
private theorem row6512 : Tight 6512 := PureSuccessorExactClock.certifyWithin 6512 (exponent 6512/20) 19432 (by decide +kernel)
private theorem row6513 : Tight 6513 := PureSuccessorExactClock.certifyWithin 6513 (exponent 6513/20) 19160 (by decide +kernel)
private theorem row6514 : Tight 6514 := PureSuccessorExactClock.certifyWithin 6514 (exponent 6514/20) 20717 (by decide +kernel)
private theorem row6515 : Tight 6515 := PureSuccessorExactClock.certifyWithin 6515 (exponent 6515/20) 20428 (by decide +kernel)
private theorem row6516 : Tight 6516 := PureSuccessorExactClock.certifyWithin 6516 (exponent 6516/20) 20761 (by decide +kernel)
private theorem row6517 : Tight 6517 := PureSuccessorExactClock.certifyWithin 6517 (exponent 6517/20) 20429 (by decide +kernel)
private theorem row6518 : Tight 6518 := PureSuccessorExactClock.certifyWithin 6518 (exponent 6518/20) 20005 (by decide +kernel)
private theorem row6519 : Tight 6519 := PureSuccessorExactClock.certifyWithin 6519 (exponent 6519/20) 19639 (by decide +kernel)
private theorem row6520 : Tight 6520 := PureSuccessorExactClock.certifyWithin 6520 (exponent 6520/20) 20581 (by decide +kernel)
private theorem row6521 : Tight 6521 := PureSuccessorExactClock.certifyWithin 6521 (exponent 6521/20) 20190 (by decide +kernel)
private theorem row6522 : Tight 6522 := PureSuccessorExactClock.certifyWithin 6522 (exponent 6522/20) 21018 (by decide +kernel)
private theorem row6523 : Tight 6523 := PureSuccessorExactClock.certifyWithin 6523 (exponent 6523/20) 20751 (by decide +kernel)
private theorem row6524 : Tight 6524 := PureSuccessorExactClock.certifyWithin 6524 (exponent 6524/20) 20384 (by decide +kernel)
private theorem row6525 : Tight 6525 := PureSuccessorExactClock.certifyWithin 6525 (exponent 6525/20) 19990 (by decide +kernel)
private theorem row6526 : Tight 6526 := PureSuccessorExactClock.certifyWithin 6526 (exponent 6526/20) 20834 (by decide +kernel)
private theorem row6527 : Tight 6527 := PureSuccessorExactClock.certifyWithin 6527 (exponent 6527/20) 20512 (by decide +kernel)

private theorem bank6400 (i : Fin 64) : Tight (6400+i.val) := by
  fin_cases i
  · exact row6400
  · exact row6401
  · exact row6402
  · exact row6403
  · exact row6404
  · exact row6405
  · exact row6406
  · exact row6407
  · exact row6408
  · exact row6409
  · exact row6410
  · exact row6411
  · exact row6412
  · exact row6413
  · exact row6414
  · exact row6415
  · exact row6416
  · exact row6417
  · exact row6418
  · exact row6419
  · exact row6420
  · exact row6421
  · exact row6422
  · exact row6423
  · exact row6424
  · exact row6425
  · exact row6426
  · exact row6427
  · exact row6428
  · exact row6429
  · exact row6430
  · exact row6431
  · exact row6432
  · exact row6433
  · exact row6434
  · exact row6435
  · exact row6436
  · exact row6437
  · exact row6438
  · exact row6439
  · exact row6440
  · exact row6441
  · exact row6442
  · exact row6443
  · exact row6444
  · exact row6445
  · exact row6446
  · exact row6447
  · exact row6448
  · exact row6449
  · exact row6450
  · exact row6451
  · exact row6452
  · exact row6453
  · exact row6454
  · exact row6455
  · exact row6456
  · exact row6457
  · exact row6458
  · exact row6459
  · exact row6460
  · exact row6461
  · exact row6462
  · exact row6463

private theorem bank6464 (i : Fin 64) : Tight (6464+i.val) := by
  fin_cases i
  · exact row6464
  · exact row6465
  · exact row6466
  · exact row6467
  · exact row6468
  · exact row6469
  · exact row6470
  · exact row6471
  · exact row6472
  · exact row6473
  · exact row6474
  · exact row6475
  · exact row6476
  · exact row6477
  · exact row6478
  · exact row6479
  · exact row6480
  · exact row6481
  · exact row6482
  · exact row6483
  · exact row6484
  · exact row6485
  · exact row6486
  · exact row6487
  · exact row6488
  · exact row6489
  · exact row6490
  · exact row6491
  · exact row6492
  · exact row6493
  · exact row6494
  · exact row6495
  · exact row6496
  · exact row6497
  · exact row6498
  · exact row6499
  · exact row6500
  · exact row6501
  · exact row6502
  · exact row6503
  · exact row6504
  · exact row6505
  · exact row6506
  · exact row6507
  · exact row6508
  · exact row6509
  · exact row6510
  · exact row6511
  · exact row6512
  · exact row6513
  · exact row6514
  · exact row6515
  · exact row6516
  · exact row6517
  · exact row6518
  · exact row6519
  · exact row6520
  · exact row6521
  · exact row6522
  · exact row6523
  · exact row6524
  · exact row6525
  · exact row6526
  · exact row6527

theorem certificates (t : ℕ) (lo : 6400 ≤ t) (hi : t < 6528) : Tight t := by
  by_cases early : t < 6464
  · have cert := bank6400 ⟨t-6400, by omega⟩
    change Tight (6400+(t-6400)) at cert
    rwa [Nat.add_sub_of_le lo] at cert
  have cert := bank6464 ⟨t-6464, by omega⟩
  change Tight (6464+(t-6464)) at cert
  rwa [Nat.add_sub_of_le (by omega : 6464≤t)] at cert

theorem bothRanks (t : ℕ) (lo : 4096 ≤ t) (hi : t < 6528) :
    Paid t ∧ PureConsecutiveUpper.Certified t := by
  by_cases early : t < 6400
  · exact PureSuccessorUpper6272.bothRanks t lo early
  obtain ⟨i, deadline, paid⟩ := certificates t (by omega) hi
  have room : exponent t/20 ≤ exponent t/18 := by omega
  have receipt : Paid t := ⟨i, deadline.trans room, paid⟩
  exact ⟨receipt, PureUpperRankTransfer.original receipt⟩

#print axioms certificates
#print axioms bothRanks
end CollatzConjecture.PureSuccessorUpper6400
