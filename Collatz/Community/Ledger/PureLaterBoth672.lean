import Collatz.Community.Ledger.PureLaterBoth608

namespace CollatzConjecture.PureLaterBoth672
open MixedLateSquare TriplingNineStackedThree PureLaterRankTransfer

set_option exponentiation.threshold 50000
set_option maxRecDepth 160000
set_option maxHeartbeats 22000000

def Paid (t : ℕ) : Prop :=
  PaidExit t (PureSuccessorLower5120.lowerExit t) ∧ PaidExit t (PureExitSandwich.U (grade t))

private theorem certify (t l u : ℕ)
    (lower : check t l (PureSuccessorLower5120.lowerExit t)=true)
    (upper : check t u (PureExitSandwich.U (grade t))=true) : Paid t :=
  ⟨of_check t l _ lower, of_check t u _ upper⟩

private theorem row672 : Paid 672 := certify 672 16479 542 (by decide +kernel) (by decide +kernel)
private theorem row673 : Paid 673 := certify 673 16446 585 (by decide +kernel) (by decide +kernel)
private theorem row674 : Paid 674 := certify 674 16399 576 (by decide +kernel) (by decide +kernel)
private theorem row675 : Paid 675 := certify 675 16150 536 (by decide +kernel) (by decide +kernel)
private theorem row676 : Paid 676 := certify 676 16330 529 (by decide +kernel) (by decide +kernel)
private theorem row677 : Paid 677 := certify 677 16285 529 (by decide +kernel) (by decide +kernel)
private theorem row678 : Paid 678 := certify 678 16253 525 (by decide +kernel) (by decide +kernel)
private theorem row679 : Paid 679 := certify 679 16199 508 (by decide +kernel) (by decide +kernel)
private theorem row680 : Paid 680 := certify 680 16151 524 (by decide +kernel) (by decide +kernel)
private theorem row681 : Paid 681 := certify 681 16105 485 (by decide +kernel) (by decide +kernel)
private theorem row682 : Paid 682 := certify 682 16962 565 (by decide +kernel) (by decide +kernel)
private theorem row683 : Paid 683 := certify 683 16932 564 (by decide +kernel) (by decide +kernel)
private theorem row684 : Paid 684 := certify 684 16883 511 (by decide +kernel) (by decide +kernel)
private theorem row685 : Paid 685 := certify 685 16833 545 (by decide +kernel) (by decide +kernel)
private theorem row686 : Paid 686 := certify 686 16774 535 (by decide +kernel) (by decide +kernel)
private theorem row687 : Paid 687 := certify 687 16725 571 (by decide +kernel) (by decide +kernel)
private theorem row688 : Paid 688 := certify 688 16661 593 (by decide +kernel) (by decide +kernel)
private theorem row689 : Paid 689 := certify 689 16628 594 (by decide +kernel) (by decide +kernel)
private theorem row690 : Paid 690 := certify 690 16592 546 (by decide +kernel) (by decide +kernel)
private theorem row691 : Paid 691 := certify 691 16721 518 (by decide +kernel) (by decide +kernel)
private theorem row692 : Paid 692 := certify 692 16846 533 (by decide +kernel) (by decide +kernel)
private theorem row693 : Paid 693 := certify 693 16637 489 (by decide +kernel) (by decide +kernel)
private theorem row694 : Paid 694 := certify 694 16766 508 (by decide +kernel) (by decide +kernel)
private theorem row695 : Paid 695 := certify 695 16730 569 (by decide +kernel) (by decide +kernel)
private theorem row696 : Paid 696 := certify 696 16686 535 (by decide +kernel) (by decide +kernel)
private theorem row697 : Paid 697 := certify 697 16644 586 (by decide +kernel) (by decide +kernel)
private theorem row698 : Paid 698 := certify 698 16598 554 (by decide +kernel) (by decide +kernel)
private theorem row699 : Paid 699 := certify 699 16929 514 (by decide +kernel) (by decide +kernel)
private theorem row700 : Paid 700 := certify 700 16890 586 (by decide +kernel) (by decide +kernel)
private theorem row701 : Paid 701 := certify 701 16857 597 (by decide +kernel) (by decide +kernel)
private theorem row702 : Paid 702 := certify 702 16826 617 (by decide +kernel) (by decide +kernel)
private theorem row703 : Paid 703 := certify 703 16784 514 (by decide +kernel) (by decide +kernel)
private theorem row704 : Paid 704 := certify 704 16751 577 (by decide +kernel) (by decide +kernel)
private theorem row705 : Paid 705 := certify 705 16717 509 (by decide +kernel) (by decide +kernel)
private theorem row706 : Paid 706 := certify 706 17201 481 (by decide +kernel) (by decide +kernel)
private theorem row707 : Paid 707 := certify 707 17169 552 (by decide +kernel) (by decide +kernel)
private theorem row708 : Paid 708 := certify 708 17112 550 (by decide +kernel) (by decide +kernel)
private theorem row709 : Paid 709 := certify 709 17480 586 (by decide +kernel) (by decide +kernel)
private theorem row710 : Paid 710 := certify 710 17453 469 (by decide +kernel) (by decide +kernel)
private theorem row711 : Paid 711 := certify 711 17395 540 (by decide +kernel) (by decide +kernel)
private theorem row712 : Paid 712 := certify 712 17349 543 (by decide +kernel) (by decide +kernel)
private theorem row713 : Paid 713 := certify 713 17302 534 (by decide +kernel) (by decide +kernel)
private theorem row714 : Paid 714 := certify 714 17271 558 (by decide +kernel) (by decide +kernel)
private theorem row715 : Paid 715 := certify 715 17239 561 (by decide +kernel) (by decide +kernel)
private theorem row716 : Paid 716 := certify 716 17287 560 (by decide +kernel) (by decide +kernel)
private theorem row717 : Paid 717 := certify 717 17255 543 (by decide +kernel) (by decide +kernel)
private theorem row718 : Paid 718 := certify 718 17496 535 (by decide +kernel) (by decide +kernel)
private theorem row719 : Paid 719 := certify 719 17442 494 (by decide +kernel) (by decide +kernel)
private theorem row720 : Paid 720 := certify 720 17418 554 (by decide +kernel) (by decide +kernel)
private theorem row721 : Paid 721 := certify 721 17378 539 (by decide +kernel) (by decide +kernel)
private theorem row722 : Paid 722 := certify 722 17709 564 (by decide +kernel) (by decide +kernel)
private theorem row723 : Paid 723 := certify 723 17671 571 (by decide +kernel) (by decide +kernel)
private theorem row724 : Paid 724 := certify 724 17644 527 (by decide +kernel) (by decide +kernel)
private theorem row725 : Paid 725 := certify 725 17606 549 (by decide +kernel) (by decide +kernel)
private theorem row726 : Paid 726 := certify 726 17560 543 (by decide +kernel) (by decide +kernel)
private theorem row727 : Paid 727 := certify 727 17529 579 (by decide +kernel) (by decide +kernel)
private theorem row728 : Paid 728 := certify 728 17501 590 (by decide +kernel) (by decide +kernel)
private theorem row729 : Paid 729 := certify 729 17463 540 (by decide +kernel) (by decide +kernel)
private theorem row730 : Paid 730 := certify 730 17421 511 (by decide +kernel) (by decide +kernel)
private theorem row731 : Paid 731 := certify 731 17769 555 (by decide +kernel) (by decide +kernel)
private theorem row732 : Paid 732 := certify 732 17717 583 (by decide +kernel) (by decide +kernel)
private theorem row733 : Paid 733 := certify 733 17676 554 (by decide +kernel) (by decide +kernel)
private theorem row734 : Paid 734 := certify 734 17650 525 (by decide +kernel) (by decide +kernel)
private theorem row735 : Paid 735 := certify 735 17727 574 (by decide +kernel) (by decide +kernel)

private theorem rows (i : Fin 64) : Paid (672 + i.val) := by
  fin_cases i
  · exact row672
  · exact row673
  · exact row674
  · exact row675
  · exact row676
  · exact row677
  · exact row678
  · exact row679
  · exact row680
  · exact row681
  · exact row682
  · exact row683
  · exact row684
  · exact row685
  · exact row686
  · exact row687
  · exact row688
  · exact row689
  · exact row690
  · exact row691
  · exact row692
  · exact row693
  · exact row694
  · exact row695
  · exact row696
  · exact row697
  · exact row698
  · exact row699
  · exact row700
  · exact row701
  · exact row702
  · exact row703
  · exact row704
  · exact row705
  · exact row706
  · exact row707
  · exact row708
  · exact row709
  · exact row710
  · exact row711
  · exact row712
  · exact row713
  · exact row714
  · exact row715
  · exact row716
  · exact row717
  · exact row718
  · exact row719
  · exact row720
  · exact row721
  · exact row722
  · exact row723
  · exact row724
  · exact row725
  · exact row726
  · exact row727
  · exact row728
  · exact row729
  · exact row730
  · exact row731
  · exact row732
  · exact row733
  · exact row734
  · exact row735

theorem certificates (t : ℕ) (lo : 672 ≤ t) (hi : t < 736) : Paid t := by
  have h := rows ⟨t-672, by omega⟩
  change Paid (672+(t-672)) at h
  rwa [Nat.add_sub_of_le lo] at h

theorem earlyComparison (t : ℕ) (hi : t < 736) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) := by
  by_cases h : t < 672
  · exact PureLaterBoth608.earlyComparison t h inv
  obtain ⟨lower, upper⟩ := certificates t (by omega) hi
  exact bothRanks lower upper inv

#print axioms certificates
#print axioms earlyComparison
end CollatzConjecture.PureLaterBoth672
