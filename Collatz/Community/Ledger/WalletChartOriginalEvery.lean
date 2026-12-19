import Collatz.Community.Ledger.WalletChartSignedReplay
import Collatz.Community.Ledger.WalletCriticalBookTransfer
import Collatz.Community.Ledger.WalletTernaryNative
namespace CollatzConjecture.WalletChartOriginalEvery
open WalletChartNaturalPrice (Match Fee realization)
open WalletCriticalSampleCheck (Row axis)
open WalletCriticalBookPrices (idx index_eq)
open WalletPumpedContacts (value clock)
open WalletCriticalBookTransfer (Licensed)
open WalletLadderWords (C up)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open Row314PaidCrossed (PaidCrossed)
def Guard (x:ℕ):Prop:=∃z b R j h k n, x=axis z R ∧ Licensed z R ∧ Match z b R j h k n ∧ Fee z b j h 0
theorem original {z b R j g u} (raw:2^g*C u<2^30*axis z R) (lic:Licensed z R)
    (lo:shortcutStep^[20+j] (C u)=shortcutStep^[clock z] (value b (axis z R)))
    (hi:shortcutStep^[20+j] (up (C u))=shortcutStep^[clock z] (value (!b) (axis z R))):
    2^g*old (C u)<old (axis z R) ∧ PaidCrossed old (idx z R):=by
  have bound:2^g*old (C u)<old (axis z R):=by
    calc
      _≤2^g*(K*C u):=Nat.mul_le_mul_left _ (WalletCurrentGateBlocks.ceiling _)
      _=K*(2^g*C u):=by ring
      _<K*(2^30*axis z R):=Nat.mul_lt_mul_of_pos_left raw (Nat.succ_pos _)
      _=_:=(WalletCriticalBookTransfer.price lic).symm
  refine ⟨bound,?_⟩
  have pay:old (C u)<old (Row314CommonRank.parent (idx z R)):=by
    rw [←index_eq]
    exact (Nat.le_mul_of_pos_left _ (by positivity:0<2^g)).trans_lt bound
  have pos:0<C u:=by unfold C;omega
  have mod9:C u%9=1:=by unfold C;omega
  rw [index_eq] at lo hi
  cases b
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨_,pos,mod9,pay,⟨_,_,lo.symm⟩,⟨_,_,hi.symm⟩⟩)))
  · exact Or.inr ⟨_,pos,mod9,pay,⟨_,_,hi.symm⟩,⟨_,_,lo.symm⟩⟩
theorem buys {z b R j h k n g} (pair:Match z b R j h k n) (fit:Fee z b j h g) (lic:Licensed z R):
    ∃u:ℕ,(u:ℤ)=n ∧ 2^g*old (C u)<old (axis z R) ∧ PaidCrossed old (idx z R):=by
  obtain ⟨u,eq,raw,lo,hi⟩:=realization pair fit
  exact ⟨u,eq,original raw lic lo hi⟩
theorem no_source {z b R j h k n g} (pair:Match z b R j h k n) (fit:Fee z b j h g) (lic:Licensed z R):
    ¬Row314ResidualBuyerRank.Source (idx z R):=by
  obtain ⟨_,_,_,paid⟩:=buys pair fit lic
  exact fun source=>source.crossed paid
#print axioms buys
#print axioms no_source
end CollatzConjecture.WalletChartOriginalEvery
