import Collatz.Community.Ledger.Row298Q45SmallDonor
import Collatz.Community.Ledger.ThreeLow224RankWindow
/-! # Price of the row-303 donor `X2 = 523 + 4608 q` and of its caller on the window rank

`X2 q = 91 + 144 (3 + 32 q)` is a low row-303 number, so `W L (X2 q) = 81000 * X2 q` for every `L`;
the caller `A + 135 = 407899 + 4718592 q` is priced the same way, and `512 * W (X2 q) < W (A+135)`. -/
namespace CollatzConjecture.Row298Q45SmallDonorFee
open TriplingNineStackedThree
open Row298Q45SmallDonor (X2)

private theorem fee_donor (L q : ℕ) :
    ThreeLow224RankWindow.W L (91+144*(3+32*q))=81000*(91+144*(3+32*q)) := by
  have low : ¬2^23 ∣ 3*(91+144*(3+32*q))-1 := by
    rintro ⟨t,ht⟩
    omega
  have old : ThreeExtendedSkipRank.W (91+144*(3+32*q))=81*(91+144*(3+32*q)) := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨bad,_,_⟩|⟨_,bad⟩|⟨bad,_⟩)
      · exact off (Or.inr (Or.inl (by omega)))
      · omega
      · exact low bad
      · omega),ite_eq_right (by rintro ⟨bad,_,_⟩; omega),residueRank_303,
      ite_eq_right (by omega)]
  unfold ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩; omega),ite_eq_left (Or.inl ⟨by omega,low⟩),old]
  ring

private theorem fee_caller (L q : ℕ) :
    ThreeLow224RankWindow.W L (91+144*(2832+32768*q))=81000*(91+144*(2832+32768*q)) := by
  have low : ¬2^23 ∣ 3*(91+144*(2832+32768*q))-1 := by
    rintro ⟨t,ht⟩
    omega
  have old : ThreeExtendedSkipRank.W (91+144*(2832+32768*q))=81*(91+144*(2832+32768*q)) := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨bad,_,_⟩|⟨_,bad⟩|⟨bad,_⟩)
      · exact off (Or.inr (Or.inl (by omega)))
      · omega
      · exact low bad
      · omega),ite_eq_right (by rintro ⟨bad,_,_⟩; omega),residueRank_303,
      ite_eq_right (by omega)]
  unfold ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩; omega),ite_eq_left (Or.inl ⟨by omega,low⟩),old]
  ring

theorem donor_fee (L q : ℕ) : ThreeLow224RankWindow.W L (X2 q)=81000*X2 q := by
  have e : X2 q=91+144*(3+32*q) := by unfold X2; ring
  rw [e]
  exact fee_donor L q

theorem caller_fee (L q : ℕ) :
    ThreeLow224RankWindow.W L (407899+4718592*q)=81000*(407899+4718592*q) := by
  have e : 407899+4718592*q=91+144*(2832+32768*q) := by ring
  rw [e]
  exact fee_caller L q

theorem donor_cheaper (L q : ℕ) :
    512*ThreeLow224RankWindow.W L (X2 q)<ThreeLow224RankWindow.W L (407899+4718592*q) := by
  rw [donor_fee,caller_fee]; unfold X2; omega

#print axioms donor_cheaper
end CollatzConjecture.Row298Q45SmallDonorFee
