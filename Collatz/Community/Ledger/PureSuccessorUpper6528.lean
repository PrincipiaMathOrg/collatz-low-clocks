import Collatz.Community.Ledger.PureSuccessorUpper6400
import Collatz.Community.Ledger.PureSuccessorExactClock

namespace CollatzConjecture.PureSuccessorUpper6528
open MixedLateSquare
open PureSuccessorUpper4096 (Paid)

abbrev Tight (t : ℕ) := PureSuccessorExactClock.Receipt t (exponent t/20)

set_option exponentiation.threshold 450000
set_option maxRecDepth 200000
set_option maxHeartbeats 24000000

private theorem row6528 : Tight 6528 := PureSuccessorExactClock.certifyWithin 6528 (exponent 6528/20) 20327 (by decide +kernel)
private theorem row6529 : Tight 6529 := PureSuccessorExactClock.certifyWithin 6529 (exponent 6529/20) 20868 (by decide +kernel)
private theorem row6530 : Tight 6530 := PureSuccessorExactClock.certifyWithin 6530 (exponent 6530/20) 20601 (by decide +kernel)
private theorem row6531 : Tight 6531 := PureSuccessorExactClock.certifyWithin 6531 (exponent 6531/20) 19611 (by decide +kernel)
private theorem row6532 : Tight 6532 := PureSuccessorExactClock.certifyWithin 6532 (exponent 6532/20) 21140 (by decide +kernel)
private theorem row6533 : Tight 6533 := PureSuccessorExactClock.certifyWithin 6533 (exponent 6533/20) 20606 (by decide +kernel)
private theorem row6534 : Tight 6534 := PureSuccessorExactClock.certifyWithin 6534 (exponent 6534/20) 20860 (by decide +kernel)
private theorem row6535 : Tight 6535 := PureSuccessorExactClock.certifyWithin 6535 (exponent 6535/20) 20480 (by decide +kernel)
private theorem row6536 : Tight 6536 := PureSuccessorExactClock.certifyWithin 6536 (exponent 6536/20) 20135 (by decide +kernel)
private theorem row6537 : Tight 6537 := PureSuccessorExactClock.certifyWithin 6537 (exponent 6537/20) 19733 (by decide +kernel)
private theorem row6538 : Tight 6538 := PureSuccessorExactClock.certifyWithin 6538 (exponent 6538/20) 19536 (by decide +kernel)
private theorem row6539 : Tight 6539 := PureSuccessorExactClock.certifyWithin 6539 (exponent 6539/20) 20814 (by decide +kernel)
private theorem row6540 : Tight 6540 := PureSuccessorExactClock.certifyWithin 6540 (exponent 6540/20) 20513 (by decide +kernel)
private theorem row6541 : Tight 6541 := PureSuccessorExactClock.certifyWithin 6541 (exponent 6541/20) 20246 (by decide +kernel)
private theorem row6542 : Tight 6542 := PureSuccessorExactClock.certifyWithin 6542 (exponent 6542/20) 19987 (by decide +kernel)
private theorem row6543 : Tight 6543 := PureSuccessorExactClock.certifyWithin 6543 (exponent 6543/20) 19775 (by decide +kernel)
private theorem row6544 : Tight 6544 := PureSuccessorExactClock.certifyWithin 6544 (exponent 6544/20) 19791 (by decide +kernel)
private theorem row6545 : Tight 6545 := PureSuccessorExactClock.certifyWithin 6545 (exponent 6545/20) 19594 (by decide +kernel)
private theorem row6546 : Tight 6546 := PureSuccessorExactClock.certifyWithin 6546 (exponent 6546/20) 19317 (by decide +kernel)
private theorem row6547 : Tight 6547 := PureSuccessorExactClock.certifyWithin 6547 (exponent 6547/20) 19848 (by decide +kernel)
private theorem row6548 : Tight 6548 := PureSuccessorExactClock.certifyWithin 6548 (exponent 6548/20) 19510 (by decide +kernel)
private theorem row6549 : Tight 6549 := PureSuccessorExactClock.certifyWithin 6549 (exponent 6549/20) 20886 (by decide +kernel)
private theorem row6550 : Tight 6550 := PureSuccessorExactClock.certifyWithin 6550 (exponent 6550/20) 20611 (by decide +kernel)
private theorem row6551 : Tight 6551 := PureSuccessorExactClock.certifyWithin 6551 (exponent 6551/20) 20180 (by decide +kernel)
private theorem row6552 : Tight 6552 := PureSuccessorExactClock.certifyWithin 6552 (exponent 6552/20) 19859 (by decide +kernel)
private theorem row6553 : Tight 6553 := PureSuccessorExactClock.certifyWithin 6553 (exponent 6553/20) 19349 (by decide +kernel)
private theorem row6554 : Tight 6554 := PureSuccessorExactClock.certifyWithin 6554 (exponent 6554/20) 20266 (by decide +kernel)
private theorem row6555 : Tight 6555 := PureSuccessorExactClock.certifyWithin 6555 (exponent 6555/20) 20441 (by decide +kernel)
private theorem row6556 : Tight 6556 := PureSuccessorExactClock.certifyWithin 6556 (exponent 6556/20) 21044 (by decide +kernel)
private theorem row6557 : Tight 6557 := PureSuccessorExactClock.certifyWithin 6557 (exponent 6557/20) 20552 (by decide +kernel)
private theorem row6558 : Tight 6558 := PureSuccessorExactClock.certifyWithin 6558 (exponent 6558/20) 20299 (by decide +kernel)
private theorem row6559 : Tight 6559 := PureSuccessorExactClock.certifyWithin 6559 (exponent 6559/20) 20627 (by decide +kernel)
private theorem row6560 : Tight 6560 := PureSuccessorExactClock.certifyWithin 6560 (exponent 6560/20) 20290 (by decide +kernel)
private theorem row6561 : Tight 6561 := PureSuccessorExactClock.certifyWithin 6561 (exponent 6561/20) 20717 (by decide +kernel)
private theorem row6562 : Tight 6562 := PureSuccessorExactClock.certifyWithin 6562 (exponent 6562/20) 20410 (by decide +kernel)
private theorem row6563 : Tight 6563 := PureSuccessorExactClock.certifyWithin 6563 (exponent 6563/20) 21238 (by decide +kernel)
private theorem row6564 : Tight 6564 := PureSuccessorExactClock.certifyWithin 6564 (exponent 6564/20) 20995 (by decide +kernel)
private theorem row6565 : Tight 6565 := PureSuccessorExactClock.certifyWithin 6565 (exponent 6565/20) 20697 (by decide +kernel)
private theorem row6566 : Tight 6566 := PureSuccessorExactClock.certifyWithin 6566 (exponent 6566/20) 20287 (by decide +kernel)
private theorem row6567 : Tight 6567 := PureSuccessorExactClock.certifyWithin 6567 (exponent 6567/20) 19993 (by decide +kernel)
private theorem row6568 : Tight 6568 := PureSuccessorExactClock.certifyWithin 6568 (exponent 6568/20) 20727 (by decide +kernel)
private theorem row6569 : Tight 6569 := PureSuccessorExactClock.certifyWithin 6569 (exponent 6569/20) 20430 (by decide +kernel)
private theorem row6570 : Tight 6570 := PureSuccessorExactClock.certifyWithin 6570 (exponent 6570/20) 20800 (by decide +kernel)
private theorem row6571 : Tight 6571 := PureSuccessorExactClock.certifyWithin 6571 (exponent 6571/20) 19746 (by decide +kernel)
private theorem row6572 : Tight 6572 := PureSuccessorExactClock.certifyWithin 6572 (exponent 6572/20) 21676 (by decide +kernel)
private theorem row6573 : Tight 6573 := PureSuccessorExactClock.certifyWithin 6573 (exponent 6573/20) 21418 (by decide +kernel)
private theorem row6574 : Tight 6574 := PureSuccessorExactClock.certifyWithin 6574 (exponent 6574/20) 21113 (by decide +kernel)
private theorem row6575 : Tight 6575 := PureSuccessorExactClock.certifyWithin 6575 (exponent 6575/20) 20703 (by decide +kernel)
private theorem row6576 : Tight 6576 := PureSuccessorExactClock.certifyWithin 6576 (exponent 6576/20) 20325 (by decide +kernel)
private theorem row6577 : Tight 6577 := PureSuccessorExactClock.certifyWithin 6577 (exponent 6577/20) 19880 (by decide +kernel)
private theorem row6578 : Tight 6578 := PureSuccessorExactClock.certifyWithin 6578 (exponent 6578/20) 19793 (by decide +kernel)
private theorem row6579 : Tight 6579 := PureSuccessorExactClock.certifyWithin 6579 (exponent 6579/20) 20185 (by decide +kernel)
private theorem row6580 : Tight 6580 := PureSuccessorExactClock.certifyWithin 6580 (exponent 6580/20) 19894 (by decide +kernel)
private theorem row6581 : Tight 6581 := PureSuccessorExactClock.certifyWithin 6581 (exponent 6581/20) 19795 (by decide +kernel)
private theorem row6582 : Tight 6582 := PureSuccessorExactClock.certifyWithin 6582 (exponent 6582/20) 21293 (by decide +kernel)
private theorem row6583 : Tight 6583 := PureSuccessorExactClock.certifyWithin 6583 (exponent 6583/20) 20993 (by decide +kernel)
private theorem row6584 : Tight 6584 := PureSuccessorExactClock.certifyWithin 6584 (exponent 6584/20) 20557 (by decide +kernel)
private theorem row6585 : Tight 6585 := PureSuccessorExactClock.certifyWithin 6585 (exponent 6585/20) 20114 (by decide +kernel)
private theorem row6586 : Tight 6586 := PureSuccessorExactClock.certifyWithin 6586 (exponent 6586/20) 19829 (by decide +kernel)
private theorem row6587 : Tight 6587 := PureSuccessorExactClock.certifyWithin 6587 (exponent 6587/20) 20055 (by decide +kernel)
private theorem row6588 : Tight 6588 := PureSuccessorExactClock.certifyWithin 6588 (exponent 6588/20) 19791 (by decide +kernel)
private theorem row6589 : Tight 6589 := PureSuccessorExactClock.certifyWithin 6589 (exponent 6589/20) 21614 (by decide +kernel)
private theorem row6590 : Tight 6590 := PureSuccessorExactClock.certifyWithin 6590 (exponent 6590/20) 21347 (by decide +kernel)
private theorem row6591 : Tight 6591 := PureSuccessorExactClock.certifyWithin 6591 (exponent 6591/20) 20840 (by decide +kernel)

private theorem rows (i : Fin 64) : Tight (6528+i.val) := by
  fin_cases i
  · exact row6528
  · exact row6529
  · exact row6530
  · exact row6531
  · exact row6532
  · exact row6533
  · exact row6534
  · exact row6535
  · exact row6536
  · exact row6537
  · exact row6538
  · exact row6539
  · exact row6540
  · exact row6541
  · exact row6542
  · exact row6543
  · exact row6544
  · exact row6545
  · exact row6546
  · exact row6547
  · exact row6548
  · exact row6549
  · exact row6550
  · exact row6551
  · exact row6552
  · exact row6553
  · exact row6554
  · exact row6555
  · exact row6556
  · exact row6557
  · exact row6558
  · exact row6559
  · exact row6560
  · exact row6561
  · exact row6562
  · exact row6563
  · exact row6564
  · exact row6565
  · exact row6566
  · exact row6567
  · exact row6568
  · exact row6569
  · exact row6570
  · exact row6571
  · exact row6572
  · exact row6573
  · exact row6574
  · exact row6575
  · exact row6576
  · exact row6577
  · exact row6578
  · exact row6579
  · exact row6580
  · exact row6581
  · exact row6582
  · exact row6583
  · exact row6584
  · exact row6585
  · exact row6586
  · exact row6587
  · exact row6588
  · exact row6589
  · exact row6590
  · exact row6591

theorem certificates (t : ℕ) (lo : 6528 ≤ t) (hi : t < 6592) : Tight t := by
  have cert := rows ⟨t-6528, by omega⟩
  change Tight (6528+(t-6528)) at cert
  rwa [Nat.add_sub_of_le lo] at cert

theorem bothRanks (t : ℕ) (lo : 4096 ≤ t) (hi : t < 6592) :
    Paid t ∧ PureConsecutiveUpper.Certified t := by
  by_cases early : t < 6528
  · exact PureSuccessorUpper6400.bothRanks t lo early
  obtain ⟨i, deadline, paid⟩ := certificates t (by omega) hi
  have room : exponent t/20 ≤ exponent t/18 := by omega
  have receipt : Paid t := ⟨i, deadline.trans room, paid⟩
  exact ⟨receipt, PureUpperRankTransfer.original receipt⟩

#print axioms certificates
#print axioms bothRanks
end CollatzConjecture.PureSuccessorUpper6528
