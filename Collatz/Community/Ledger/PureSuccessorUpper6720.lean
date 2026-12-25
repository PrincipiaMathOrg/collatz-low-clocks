import Collatz.Community.Ledger.PureSuccessorUpper6592
import Collatz.Community.Ledger.PureSuccessorExactClock

namespace CollatzConjecture.PureSuccessorUpper6720
open MixedLateSquare
open PureSuccessorUpper4096 (Paid)

def deadline (t : ℕ) : ℕ := if t=6765 then exponent t/19 else exponent t/20

abbrev Tight (t : ℕ) := PureSuccessorExactClock.Receipt t (deadline t)

set_option exponentiation.threshold 450000
set_option maxRecDepth 200000
set_option maxHeartbeats 24000000

private theorem row6720 : Tight 6720 := PureSuccessorExactClock.certifyWithin 6720 (deadline 6720) 19896 (by decide +kernel)
private theorem row6721 : Tight 6721 := PureSuccessorExactClock.certifyWithin 6721 (deadline 6721) 19608 (by decide +kernel)
private theorem row6722 : Tight 6722 := PureSuccessorExactClock.certifyWithin 6722 (deadline 6722) 20241 (by decide +kernel)
private theorem row6723 : Tight 6723 := PureSuccessorExactClock.certifyWithin 6723 (deadline 6723) 19903 (by decide +kernel)
private theorem row6724 : Tight 6724 := PureSuccessorExactClock.certifyWithin 6724 (deadline 6724) 20350 (by decide +kernel)
private theorem row6725 : Tight 6725 := PureSuccessorExactClock.certifyWithin 6725 (deadline 6725) 20092 (by decide +kernel)
private theorem row6726 : Tight 6726 := PureSuccessorExactClock.certifyWithin 6726 (deadline 6726) 19812 (by decide +kernel)
private theorem row6727 : Tight 6727 := PureSuccessorExactClock.certifyWithin 6727 (deadline 6727) 20474 (by decide +kernel)
private theorem row6728 : Tight 6728 := PureSuccessorExactClock.certifyWithin 6728 (deadline 6728) 20235 (by decide +kernel)
private theorem row6729 : Tight 6729 := PureSuccessorExactClock.certifyWithin 6729 (deadline 6729) 20614 (by decide +kernel)
private theorem row6730 : Tight 6730 := PureSuccessorExactClock.certifyWithin 6730 (deadline 6730) 20270 (by decide +kernel)
private theorem row6731 : Tight 6731 := PureSuccessorExactClock.certifyWithin 6731 (deadline 6731) 21148 (by decide +kernel)
private theorem row6732 : Tight 6732 := PureSuccessorExactClock.certifyWithin 6732 (deadline 6732) 20870 (by decide +kernel)
private theorem row6733 : Tight 6733 := PureSuccessorExactClock.certifyWithin 6733 (deadline 6733) 20553 (by decide +kernel)
private theorem row6734 : Tight 6734 := PureSuccessorExactClock.certifyWithin 6734 (deadline 6734) 21247 (by decide +kernel)
private theorem row6735 : Tight 6735 := PureSuccessorExactClock.certifyWithin 6735 (deadline 6735) 20930 (by decide +kernel)
private theorem row6736 : Tight 6736 := PureSuccessorExactClock.certifyWithin 6736 (deadline 6736) 20607 (by decide +kernel)
private theorem row6737 : Tight 6737 := PureSuccessorExactClock.certifyWithin 6737 (deadline 6737) 20372 (by decide +kernel)
private theorem row6738 : Tight 6738 := PureSuccessorExactClock.certifyWithin 6738 (deadline 6738) 20545 (by decide +kernel)
private theorem row6739 : Tight 6739 := PureSuccessorExactClock.certifyWithin 6739 (deadline 6739) 20168 (by decide +kernel)
private theorem row6740 : Tight 6740 := PureSuccessorExactClock.certifyWithin 6740 (deadline 6740) 19952 (by decide +kernel)
private theorem row6741 : Tight 6741 := PureSuccessorExactClock.certifyWithin 6741 (deadline 6741) 19895 (by decide +kernel)
private theorem row6742 : Tight 6742 := PureSuccessorExactClock.certifyWithin 6742 (deadline 6742) 19628 (by decide +kernel)
private theorem row6743 : Tight 6743 := PureSuccessorExactClock.certifyWithin 6743 (deadline 6743) 19332 (by decide +kernel)
private theorem row6744 : Tight 6744 := PureSuccessorExactClock.certifyWithin 6744 (deadline 6744) 19078 (by decide +kernel)
private theorem row6745 : Tight 6745 := PureSuccessorExactClock.certifyWithin 6745 (deadline 6745) 19536 (by decide +kernel)
private theorem row6746 : Tight 6746 := PureSuccessorExactClock.certifyWithin 6746 (deadline 6746) 21082 (by decide +kernel)
private theorem row6747 : Tight 6747 := PureSuccessorExactClock.certifyWithin 6747 (deadline 6747) 20778 (by decide +kernel)
private theorem row6748 : Tight 6748 := PureSuccessorExactClock.certifyWithin 6748 (deadline 6748) 20472 (by decide +kernel)
private theorem row6749 : Tight 6749 := PureSuccessorExactClock.certifyWithin 6749 (deadline 6749) 20786 (by decide +kernel)
private theorem row6750 : Tight 6750 := PureSuccessorExactClock.certifyWithin 6750 (deadline 6750) 21241 (by decide +kernel)
private theorem row6751 : Tight 6751 := PureSuccessorExactClock.certifyWithin 6751 (deadline 6751) 20996 (by decide +kernel)
private theorem row6752 : Tight 6752 := PureSuccessorExactClock.certifyWithin 6752 (deadline 6752) 20704 (by decide +kernel)
private theorem row6753 : Tight 6753 := PureSuccessorExactClock.certifyWithin 6753 (deadline 6753) 20376 (by decide +kernel)
private theorem row6754 : Tight 6754 := PureSuccessorExactClock.certifyWithin 6754 (deadline 6754) 21369 (by decide +kernel)
private theorem row6755 : Tight 6755 := PureSuccessorExactClock.certifyWithin 6755 (deadline 6755) 20972 (by decide +kernel)
private theorem row6756 : Tight 6756 := PureSuccessorExactClock.certifyWithin 6756 (deadline 6756) 20598 (by decide +kernel)
private theorem row6757 : Tight 6757 := PureSuccessorExactClock.certifyWithin 6757 (deadline 6757) 20255 (by decide +kernel)
private theorem row6758 : Tight 6758 := PureSuccessorExactClock.certifyWithin 6758 (deadline 6758) 19922 (by decide +kernel)
private theorem row6759 : Tight 6759 := PureSuccessorExactClock.certifyWithin 6759 (deadline 6759) 20438 (by decide +kernel)
private theorem row6760 : Tight 6760 := PureSuccessorExactClock.certifyWithin 6760 (deadline 6760) 20088 (by decide +kernel)
private theorem row6761 : Tight 6761 := PureSuccessorExactClock.certifyWithin 6761 (deadline 6761) 19788 (by decide +kernel)
private theorem row6762 : Tight 6762 := PureSuccessorExactClock.certifyWithin 6762 (deadline 6762) 21167 (by decide +kernel)
private theorem row6763 : Tight 6763 := PureSuccessorExactClock.certifyWithin 6763 (deadline 6763) 20769 (by decide +kernel)
private theorem row6764 : Tight 6764 := PureSuccessorExactClock.certifyWithin 6764 (deadline 6764) 21574 (by decide +kernel)
private theorem row6765 : Tight 6765 := PureSuccessorExactClock.certifyWithin 6765 (deadline 6765) 22428 (by decide +kernel)
private theorem row6766 : Tight 6766 := PureSuccessorExactClock.certifyWithin 6766 (deadline 6766) 22081 (by decide +kernel)
private theorem row6767 : Tight 6767 := PureSuccessorExactClock.certifyWithin 6767 (deadline 6767) 21105 (by decide +kernel)
private theorem row6768 : Tight 6768 := PureSuccessorExactClock.certifyWithin 6768 (deadline 6768) 21481 (by decide +kernel)
private theorem row6769 : Tight 6769 := PureSuccessorExactClock.certifyWithin 6769 (deadline 6769) 21111 (by decide +kernel)
private theorem row6770 : Tight 6770 := PureSuccessorExactClock.certifyWithin 6770 (deadline 6770) 20757 (by decide +kernel)
private theorem row6771 : Tight 6771 := PureSuccessorExactClock.certifyWithin 6771 (deadline 6771) 20546 (by decide +kernel)
private theorem row6772 : Tight 6772 := PureSuccessorExactClock.certifyWithin 6772 (deadline 6772) 20249 (by decide +kernel)
private theorem row6773 : Tight 6773 := PureSuccessorExactClock.certifyWithin 6773 (deadline 6773) 20002 (by decide +kernel)
private theorem row6774 : Tight 6774 := PureSuccessorExactClock.certifyWithin 6774 (deadline 6774) 21177 (by decide +kernel)
private theorem row6775 : Tight 6775 := PureSuccessorExactClock.certifyWithin 6775 (deadline 6775) 20737 (by decide +kernel)
private theorem row6776 : Tight 6776 := PureSuccessorExactClock.certifyWithin 6776 (deadline 6776) 21898 (by decide +kernel)
private theorem row6777 : Tight 6777 := PureSuccessorExactClock.certifyWithin 6777 (deadline 6777) 21588 (by decide +kernel)
private theorem row6778 : Tight 6778 := PureSuccessorExactClock.certifyWithin 6778 (deadline 6778) 21615 (by decide +kernel)
private theorem row6779 : Tight 6779 := PureSuccessorExactClock.certifyWithin 6779 (deadline 6779) 21263 (by decide +kernel)
private theorem row6780 : Tight 6780 := PureSuccessorExactClock.certifyWithin 6780 (deadline 6780) 21217 (by decide +kernel)
private theorem row6781 : Tight 6781 := PureSuccessorExactClock.certifyWithin 6781 (deadline 6781) 21609 (by decide +kernel)
private theorem row6782 : Tight 6782 := PureSuccessorExactClock.certifyWithin 6782 (deadline 6782) 20982 (by decide +kernel)
private theorem row6783 : Tight 6783 := PureSuccessorExactClock.certifyWithin 6783 (deadline 6783) 20900 (by decide +kernel)

private theorem rows (i : Fin 64) : Tight (6720+i.val) := by
  fin_cases i
  · exact row6720
  · exact row6721
  · exact row6722
  · exact row6723
  · exact row6724
  · exact row6725
  · exact row6726
  · exact row6727
  · exact row6728
  · exact row6729
  · exact row6730
  · exact row6731
  · exact row6732
  · exact row6733
  · exact row6734
  · exact row6735
  · exact row6736
  · exact row6737
  · exact row6738
  · exact row6739
  · exact row6740
  · exact row6741
  · exact row6742
  · exact row6743
  · exact row6744
  · exact row6745
  · exact row6746
  · exact row6747
  · exact row6748
  · exact row6749
  · exact row6750
  · exact row6751
  · exact row6752
  · exact row6753
  · exact row6754
  · exact row6755
  · exact row6756
  · exact row6757
  · exact row6758
  · exact row6759
  · exact row6760
  · exact row6761
  · exact row6762
  · exact row6763
  · exact row6764
  · exact row6765
  · exact row6766
  · exact row6767
  · exact row6768
  · exact row6769
  · exact row6770
  · exact row6771
  · exact row6772
  · exact row6773
  · exact row6774
  · exact row6775
  · exact row6776
  · exact row6777
  · exact row6778
  · exact row6779
  · exact row6780
  · exact row6781
  · exact row6782
  · exact row6783

theorem certificates (t : ℕ) (lo : 6720 ≤ t) (hi : t < 6784) : Tight t := by
  have cert := rows ⟨t-6720, by omega⟩
  change Tight (6720+(t-6720)) at cert
  rwa [Nat.add_sub_of_le lo] at cert

theorem bothRanks (t : ℕ) (lo : 4096 ≤ t) (hi : t < 6784) :
    Paid t ∧ PureConsecutiveUpper.Certified t := by
  by_cases early : t < 6720
  · exact PureSuccessorUpper6592.bothRanks t lo early
  obtain ⟨i, clockBound, paid⟩ := certificates t (by omega) hi
  have room : deadline t ≤ exponent t/18 := by
    unfold deadline
    split <;> omega
  have receipt : Paid t := ⟨i, clockBound.trans room, paid⟩
  exact ⟨receipt, PureUpperRankTransfer.original receipt⟩

theorem certificatesTwentieth (t : ℕ) (lo : 6720≤t) (hi : t<6784) (except : t≠6765) :
    PureSuccessorExactClock.Receipt t (exponent t/20) := by
  simpa [Tight,deadline,except] using certificates t lo hi

#print axioms certificates
#print axioms certificatesTwentieth
#print axioms bothRanks
end CollatzConjecture.PureSuccessorUpper6720
