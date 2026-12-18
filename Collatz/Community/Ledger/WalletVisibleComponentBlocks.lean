import Collatz.Community.Ledger.WalletRow314ComponentBlocks
import Collatz.Community.Ledger.WalletDirectSource
namespace CollatzConjecture.WalletVisibleComponentBlocks
open Row314CommonRank (parent Paid)
open WalletWholeWindow (T)
theorem actual (L m s H b : ℕ) (mp : 0 < m) (unit : ¬3∣b) :
    ∃ h j,H≤h ∧ H≤j ∧ h ≡ s [MOD m] ∧ ∀ i≤L,
      T^[j] (parent (h+i))=b ∧ T^[j] (9*parent (h+i)-1)=b ∧
      (∀ W,Paid W (h+i)) ∧ ¬Row314ResidualBuyerRank.Source (h+i) :=by
  obtain ⟨h,j,hb,jb,addr,fam⟩:=WalletRow314ComponentBlocks.owners L m s H b mp unit
  refine ⟨h,j,hb,jb,addr,?_⟩
  intro i il
  obtain ⟨lo,hi⟩:=fam i il
  have contact:=lo.trans hi.symm
  exact ⟨lo,hi,fun _=>Or.inl ⟨j,contact⟩,WalletDirectSource.exclude rfl contact⟩
#print axioms actual
end CollatzConjecture.WalletVisibleComponentBlocks
