import Collatz.Community.Ledger.PureLaterBoth672

namespace CollatzConjecture.PureLaterBoth736
open MixedLateSquare TriplingNineStackedThree PureLaterRankTransfer

set_option exponentiation.threshold 55000
set_option maxRecDepth 160000
set_option maxHeartbeats 22000000

def Paid (t : ℕ) : Prop :=
  PaidExit t (PureSuccessorLower5120.lowerExit t) ∧ PaidExit t (PureExitSandwich.U (grade t))

private theorem certify (t l u : ℕ)
    (lower : check t l (PureSuccessorLower5120.lowerExit t)=true)
    (upper : check t u (PureExitSandwich.U (grade t))=true) : Paid t :=
  ⟨of_check t l _ lower, of_check t u _ upper⟩

private theorem row736 : Paid 736 := certify 736 17778 530 (by decide +kernel) (by decide +kernel)
private theorem row737 : Paid 737 := certify 737 17741 558 (by decide +kernel) (by decide +kernel)
private theorem row738 : Paid 738 := certify 738 17723 562 (by decide +kernel) (by decide +kernel)
private theorem row739 : Paid 739 := certify 739 17684 520 (by decide +kernel) (by decide +kernel)
private theorem row740 : Paid 740 := certify 740 17946 570 (by decide +kernel) (by decide +kernel)
private theorem row741 : Paid 741 := certify 741 17901 542 (by decide +kernel) (by decide +kernel)
private theorem row742 : Paid 742 := certify 742 17861 565 (by decide +kernel) (by decide +kernel)
private theorem row743 : Paid 743 := certify 743 17818 523 (by decide +kernel) (by decide +kernel)
private theorem row744 : Paid 744 := certify 744 17786 565 (by decide +kernel) (by decide +kernel)
private theorem row745 : Paid 745 := certify 745 17733 518 (by decide +kernel) (by decide +kernel)
private theorem row746 : Paid 746 := certify 746 17696 552 (by decide +kernel) (by decide +kernel)
private theorem row747 : Paid 747 := certify 747 17655 590 (by decide +kernel) (by decide +kernel)
private theorem row748 : Paid 748 := certify 748 18201 557 (by decide +kernel) (by decide +kernel)
private theorem row749 : Paid 749 := certify 749 18166 536 (by decide +kernel) (by decide +kernel)
private theorem row750 : Paid 750 := certify 750 18128 552 (by decide +kernel) (by decide +kernel)
private theorem row751 : Paid 751 := certify 751 18090 594 (by decide +kernel) (by decide +kernel)
private theorem row752 : Paid 752 := certify 752 18044 594 (by decide +kernel) (by decide +kernel)
private theorem row753 : Paid 753 := certify 753 18328 551 (by decide +kernel) (by decide +kernel)
private theorem row754 : Paid 754 := certify 754 18297 521 (by decide +kernel) (by decide +kernel)
private theorem row755 : Paid 755 := certify 755 18256 571 (by decide +kernel) (by decide +kernel)
private theorem row756 : Paid 756 := certify 756 18219 590 (by decide +kernel) (by decide +kernel)
private theorem row757 : Paid 757 := certify 757 18167 555 (by decide +kernel) (by decide +kernel)
private theorem row758 : Paid 758 := certify 758 18141 584 (by decide +kernel) (by decide +kernel)
private theorem row759 : Paid 759 := certify 759 18112 514 (by decide +kernel) (by decide +kernel)
private theorem row760 : Paid 760 := certify 760 18079 557 (by decide +kernel) (by decide +kernel)
private theorem row761 : Paid 761 := certify 761 18163 511 (by decide +kernel) (by decide +kernel)
private theorem row762 : Paid 762 := certify 762 18122 532 (by decide +kernel) (by decide +kernel)
private theorem row763 : Paid 763 := certify 763 18095 604 (by decide +kernel) (by decide +kernel)
private theorem row764 : Paid 764 := certify 764 18278 571 (by decide +kernel) (by decide +kernel)
private theorem row765 : Paid 765 := certify 765 18010 607 (by decide +kernel) (by decide +kernel)
private theorem row766 : Paid 766 := certify 766 18303 567 (by decide +kernel) (by decide +kernel)
private theorem row767 : Paid 767 := certify 767 18275 592 (by decide +kernel) (by decide +kernel)
private theorem row768 : Paid 768 := certify 768 18250 589 (by decide +kernel) (by decide +kernel)
private theorem row769 : Paid 769 := certify 769 18216 601 (by decide +kernel) (by decide +kernel)
private theorem row770 : Paid 770 := certify 770 18190 584 (by decide +kernel) (by decide +kernel)
private theorem row771 : Paid 771 := certify 771 18147 541 (by decide +kernel) (by decide +kernel)
private theorem row772 : Paid 772 := certify 772 18455 613 (by decide +kernel) (by decide +kernel)
private theorem row773 : Paid 773 := certify 773 18587 630 (by decide +kernel) (by decide +kernel)
private theorem row774 : Paid 774 := certify 774 18545 524 (by decide +kernel) (by decide +kernel)
private theorem row775 : Paid 775 := certify 775 18507 554 (by decide +kernel) (by decide +kernel)
private theorem row776 : Paid 776 := certify 776 18475 575 (by decide +kernel) (by decide +kernel)
private theorem row777 : Paid 777 := certify 777 18436 557 (by decide +kernel) (by decide +kernel)
private theorem row778 : Paid 778 := certify 778 18410 575 (by decide +kernel) (by decide +kernel)
private theorem row779 : Paid 779 := certify 779 18363 534 (by decide +kernel) (by decide +kernel)
private theorem row780 : Paid 780 := certify 780 18780 597 (by decide +kernel) (by decide +kernel)
private theorem row781 : Paid 781 := certify 781 18734 567 (by decide +kernel) (by decide +kernel)
private theorem row782 : Paid 782 := certify 782 18878 646 (by decide +kernel) (by decide +kernel)
private theorem row783 : Paid 783 := certify 783 18845 595 (by decide +kernel) (by decide +kernel)
private theorem row784 : Paid 784 := certify 784 18805 553 (by decide +kernel) (by decide +kernel)
private theorem row785 : Paid 785 := certify 785 18774 623 (by decide +kernel) (by decide +kernel)
private theorem row786 : Paid 786 := certify 786 18705 551 (by decide +kernel) (by decide +kernel)
private theorem row787 : Paid 787 := certify 787 18664 552 (by decide +kernel) (by decide +kernel)
private theorem row788 : Paid 788 := certify 788 19054 555 (by decide +kernel) (by decide +kernel)
private theorem row789 : Paid 789 := certify 789 19024 628 (by decide +kernel) (by decide +kernel)
private theorem row790 : Paid 790 := certify 790 18985 586 (by decide +kernel) (by decide +kernel)
private theorem row791 : Paid 791 := certify 791 18948 621 (by decide +kernel) (by decide +kernel)
private theorem row792 : Paid 792 := certify 792 19142 580 (by decide +kernel) (by decide +kernel)
private theorem row793 : Paid 793 := certify 793 19229 643 (by decide +kernel) (by decide +kernel)
private theorem row794 : Paid 794 := certify 794 19199 605 (by decide +kernel) (by decide +kernel)
private theorem row795 : Paid 795 := certify 795 19161 581 (by decide +kernel) (by decide +kernel)
private theorem row796 : Paid 796 := certify 796 19126 537 (by decide +kernel) (by decide +kernel)
private theorem row797 : Paid 797 := certify 797 19077 559 (by decide +kernel) (by decide +kernel)
private theorem row798 : Paid 798 := certify 798 19022 608 (by decide +kernel) (by decide +kernel)
private theorem row799 : Paid 799 := certify 799 18994 579 (by decide +kernel) (by decide +kernel)

private theorem rows (i : Fin 64) : Paid (736 + i.val) := by
  fin_cases i
  · exact row736
  · exact row737
  · exact row738
  · exact row739
  · exact row740
  · exact row741
  · exact row742
  · exact row743
  · exact row744
  · exact row745
  · exact row746
  · exact row747
  · exact row748
  · exact row749
  · exact row750
  · exact row751
  · exact row752
  · exact row753
  · exact row754
  · exact row755
  · exact row756
  · exact row757
  · exact row758
  · exact row759
  · exact row760
  · exact row761
  · exact row762
  · exact row763
  · exact row764
  · exact row765
  · exact row766
  · exact row767
  · exact row768
  · exact row769
  · exact row770
  · exact row771
  · exact row772
  · exact row773
  · exact row774
  · exact row775
  · exact row776
  · exact row777
  · exact row778
  · exact row779
  · exact row780
  · exact row781
  · exact row782
  · exact row783
  · exact row784
  · exact row785
  · exact row786
  · exact row787
  · exact row788
  · exact row789
  · exact row790
  · exact row791
  · exact row792
  · exact row793
  · exact row794
  · exact row795
  · exact row796
  · exact row797
  · exact row798
  · exact row799

theorem certificates (t : ℕ) (lo : 736 ≤ t) (hi : t < 800) : Paid t := by
  have h := rows ⟨t-736, by omega⟩
  change Paid (736+(t-736)) at h
  rwa [Nat.add_sub_of_le lo] at h

theorem earlyComparison (t : ℕ) (hi : t < 800) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) := by
  by_cases h : t < 736
  · exact PureLaterBoth672.earlyComparison t h inv
  obtain ⟨lower, upper⟩ := certificates t (by omega) hi
  exact bothRanks lower upper inv

#print axioms certificates
#print axioms earlyComparison
end CollatzConjecture.PureLaterBoth736
