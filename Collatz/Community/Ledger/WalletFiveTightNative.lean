import Collatz.Community.Ledger.WalletFiveTightBook
import Collatz.Community.Ledger.WalletFivePolePurchases
import Collatz.Community.Ledger.WalletPoleRawUpgrade
namespace CollatzConjecture.WalletFiveTightNative
open ThreeHeightSixGateCertificates (value)
open WalletMixedPoleSheets (Sheet ownerForm)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
private theorem native (o t : ℕ) (ok : o=237093 ∨ o=1521168) :
    old (value (ownerForm o) t)=K*value (ownerForm o) t := by
  rcases ok with rfl|rfl
  · exact WalletFivePolePurchases.native (by change (7892904754+14693280768*t)%2304=2098;omega) (WalletActualPolePrices.unit_237093 t)
  · exact WalletFivePolePurchases.native (by change (301043708722+396718580736*t)%2304=2098;omega) (WalletActualPolePrices.unit_1521168 t)
theorem pay {s : Sheet} (mem : s∈WalletFiveTightBook.rows) (t : ℕ) {P : ℕ→Prop}
    (inv : ∀n,P n↔P (shortcutStep n)) (below : Row314CommonRank.Below old P (value s.edge.b t)) :
    let b:=value s.edge.b t;let d:=value s.edge.d t
    5*old d<old b ∧ 999*old b<5000*old d ∧ ThreeLowPairRank.Q P b := by
  intro b d
  obtain ⟨o,B,D,pos,lo,hi,x,y⟩:=WalletFiveTightBook.receipt mem t
  have pb : old b=K*b := by dsimp only [b];rw [B,native _ _ o]
  have pd : old d=K*d := by dsimp only [d];rw [D,native _ _ (Or.inl rfl)]
  have kp : 0<K := Nat.succ_pos _
  have gl : 5*old d<old b := by rw [pd,pb,Nat.mul_left_comm];exact Nat.mul_lt_mul_of_pos_left lo kp
  refine ⟨gl,?_,?_⟩
  · rw [pb,pd,Nat.mul_left_comm 999 K,Nat.mul_left_comm 5000 K];exact Nat.mul_lt_mul_of_pos_left hi kp
  · apply WalletPoleRawUpgrade.pay s.edge.cross inv below pos
    · rw [D];change (7892904754+14693280768*_)%9=1;omega
    · exact (Nat.le_mul_of_pos_left _ (by decide : 0<5)).trans_lt gl
    · exact ⟨s.edge.li,s.edge.lj,x⟩
    · exact ⟨s.edge.ui,s.edge.uj,y⟩
#print axioms pay
end CollatzConjecture.WalletFiveTightNative
