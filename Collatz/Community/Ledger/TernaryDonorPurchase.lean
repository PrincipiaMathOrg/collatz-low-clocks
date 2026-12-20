import Collatz.Community.Ledger.TernaryDonorWords
import Collatz.Community.Ledger.CommonPredecessorWallet
import Collatz.Community.Ledger.BoundedRepresentativePurchase
namespace CollatzConjecture.TernaryDonorPurchase
open Function TriplingNineStackedThree EvenCoverActualParent TernaryDonorWords
open IndependentParentFrontier (Q)
open private floor224 from Collatz.Community.Ledger.ThreeExtendedSkipRank
open private special_paid from Collatz.Community.Ledger.ThreeLow224RankWindow
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- Exact price of every ordinary row-303 donor outside the exceptional
binary residue. The donor strips all satisfy these two tests. -/
theorem price {x : ℕ} (row : x%144=91) (phase : x%128≠43) : W x=81000*x := by
  have other : x%288≠244 ∧ x%288≠82 := by omega
  have bot : Bottom x := Or.inr (Or.inl row)
  have low : ¬2^23 ∣ 3*x-1 := by rintro ⟨m,e⟩;norm_num at e;omega
  have ext : ThreeExtendedSkipRank.W x=81*x := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨bad,_,_⟩|⟨_,bad⟩|⟨bad,_⟩)
      · exact off bot
      · omega
      · exact low bad
      · omega),ite_eq_right (by rintro ⟨bad,_,_⟩;omega)]
    unfold residueRank residueMultiplier
    rw [ite_eq_right other.1,ite_eq_left row,ite_eq_right (by omega : x/144%8≠5),ThreeOriginalPrices.rank_bottom x bot]
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩;omega),ite_eq_left (Or.inl ⟨row,low⟩),ext];ring

theorem transfer {s : Strip} (mem : s∈strips) (i : ℕ)
    {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) : Q P (source s i) ↔ Q P (donor s i) := by
  obtain ⟨lo,hi⟩:=contacts mem i
  have a:=BoundedRepresentativePurchase.forward (donor s i) s.clocks inv
  have b:=BoundedRepresentativePurchase.forward (source s i) 3 inv
  have c:=BoundedRepresentativePurchase.forward (9*donor s i-1) (s.clocks+1) inv
  have d:=BoundedRepresentativePurchase.forward (9*source s i-1) 4 inv
  rw [lo] at a
  rw [hi] at c
  have left:=a.trans b.symm
  have right:=c.trans d.symm
  exact ⟨fun h => left.trans (h.trans right.symm),fun h => left.symm.trans (h.trans right)⟩

theorem direct {s : Strip} (mem : s∈strips) (i : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (source s i)) (fit : 81000*donor s i<W (source s i)) :
    Q P (source s i) := by
  obtain ⟨row,phase,_,_⟩:=prices mem i
  apply (transfer mem i inv).mpr
  exact below _ (by omega) (by omega) ((price row phase).trans_lt fit)

theorem primary_paid (i : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (7444+7776*i)) : Q P (7444+7776*i) := by
  have bot : Bottom (source primary i) := Or.inl (prices primary_mem i).2.2.1
  exact direct primary_mem i inv below ((primary_cost i).trans_le (ScaledOuterWallet.floor bot))

/-- Every height in every strip is paid. The previously funded exceptional
2^39 row handles the only case of the original 224 wallet below 81000B. -/
theorem pay {s : Strip} (mem : s∈strips) (i : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith W P (source s i)) :
    Q P (source s i) := by
  let k:=s.index+s.modulus*i
  have form : source s i=244+288*k:=positions mem i
  by_cases hi : 2^39 ∣ 56+72*k
  · rw [form] at below ⊢;exact special_paid inv 1 k hi below
  have floor : 81000*source s i≤W (source s i) := by
    rw [form]
    have bound:=floor224 k
    unfold W ThreeLow224RankWindow.W
    have quot : (244+288*k)/288=k := by omega
    rw [ite_eq_right (by rintro ⟨_,h⟩;exact hi (by simpa only [quot] using h))]
    split <;> omega
  have cheaper:=(prices mem i).2.2.2
  exact direct mem i inv below ((Nat.mul_lt_mul_of_pos_left cheaper (by decide : 0<(81000:ℕ))).trans_le floor)

#print axioms price
#print axioms transfer
#print axioms primary_paid
#print axioms pay
end CollatzConjecture.TernaryDonorPurchase
