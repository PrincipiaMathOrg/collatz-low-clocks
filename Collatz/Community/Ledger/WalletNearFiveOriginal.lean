import Collatz.Community.Ledger.WalletNearFiveSharp
import Collatz.Community.Ledger.WalletRoundedNative
namespace CollatzConjecture.WalletNearFiveOriginal
open WalletNearFiveWitnesses (c m B D book)
open ThreeHeightSixGateCertificates (value)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
theorem paid {s : ℕ×ℕ} (mem : s∈book) (t h : ℕ) (atB : Row314CommonRank.parent h=value (B s) t) :
    let b:=value (B s) t
    let d:=value (D s) t
    5*old d<old b ∧ 999*old b<5000*old d ∧ Row314CommonRank.Paid old h := by
  dsimp only
  have be : value (B s) t=c+m*(s.1+3^45*t) := by change c+m*s.1+(m*3^45)*t=_;ring
  have de : value (D s) t=c+m*(s.2+2^69*t) := by change c+m*s.2+(m*2^69)*t=_;ring
  have bq : old (value (B s) t)=K*value (B s) t := by rw [be];exact WalletRoundedNative.unit_price _
  have dq : old (value (D s) t)=K*value (D s) t := by rw [de];exact WalletRoundedNative.unit_price _
  obtain ⟨lo,hi,_,_,low,high⟩:=WalletNearFiveWitnesses.receipt mem t
  have Kp : 0<K:=Nat.succ_pos _
  have l : 5*old (value (D s) t)<old (value (B s) t) := by rw [dq,bq,Nat.mul_left_comm];exact Nat.mul_lt_mul_of_pos_left lo Kp
  refine ⟨l,?_,?_⟩
  · rw [dq,bq,Nat.mul_left_comm 999 K,Nat.mul_left_comm 5000 K];exact Nat.mul_lt_mul_of_pos_left hi Kp
  · apply Or.inr;apply Or.inr;apply Or.inl
    rw [atB]
    refine ⟨value (D s) t,?_,?_,(Nat.le_mul_of_pos_left _ (by decide : 0<5)).trans_lt l,⟨0,69,by simpa using low.symm⟩,⟨0,69,by simpa using high.symm⟩⟩
    · rw [de];exact Nat.lt_of_lt_of_le (by decide : 0<c) (Nat.le_add_right ..)
    · rw [de];change (217548082+4831838208*_)%9=1;omega
#print axioms paid
end CollatzConjecture.WalletNearFiveOriginal
