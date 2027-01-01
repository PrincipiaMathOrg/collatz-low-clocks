import Collatz.Community.Ledger.WalletRoundedNative
namespace CollatzConjecture.WalletRoundedRatioNative
open WalletRoundedRational (line boundary)
open WalletRoundedRatio (Match)
open WalletRoundedNative (C M unit_price)
open Row314PrepaidFrontier (old)
open Row314CommonRank (Paid parent)
open Row314CostedPointed (K)
theorem tail {B P Q N A : ℕ} (addr : Q*B=1+P*(C+M*N)+A) (p : 0<P) (i x : ℕ) (idx : i≤N) :
    P*line C M P Q A x i < Q*(B+x) ∧ Q*(B+x)≤P*(line C M P Q A x i+M*(N-i+1)) := by
  obtain ⟨lower,upper⟩:=boundary addr (Nat.mul_pos p (by decide)) x
  have e : line C M P Q A x N=line C M P Q A x i+M*(N-i) := by
    unfold line;rw [show (A+Q*x)/(P*M)+N=((A+Q*x)/(P*M)+i)+(N-i) by omega,Nat.mul_add];omega
  rw [e] at lower upper
  exact ⟨(Nat.mul_le_mul_left P (Nat.le_add_right ..)).trans_lt lower,by
    rw [show line C M P Q A x i+M*(N-i+1)=line C M P Q A x i+M*(N-i)+M by ring];exact upper⟩

theorem paid {B P Q N A G x i h u j key : ℕ} (addr : Q*B=1+P*(C+M*N)+A)
    (qp : 0<Q) (gp : 0<G) (gain : G*Q≤P) (idx : i≤N) (atB : parent key=B+x)
    (wallet : old (B+x)=K*(B+x)) (hit : Match u j h (B+x) (line C M P Q A x i)) :
    G*old (line C M P Q A x i)<old (B+x) ∧ Paid old key := by
  let D:=line C M P Q A x i
  have pp : 0<P := (Nat.mul_pos gp qp).trans_le gain
  have cap : P*D<Q*(B+x) := (tail addr pp i x idx).1
  have less : G*D<B+x := by
    have e : Q*(G*D)<Q*(B+x) := by
      rw [show Q*(G*D)=G*Q*D by ring]
      exact (Nat.mul_le_mul_right D gain).trans_lt cap
    exact Nat.lt_of_mul_lt_mul_left e
  have price : old D=K*D := unit_price _
  have kp : 0<K:=Nat.succ_pos _
  have low : G*old D<old (B+x) := by rw [price,wallet,Nat.mul_left_comm];exact Nat.mul_lt_mul_of_pos_left less kp
  refine ⟨low,Or.inr (Or.inr (Or.inl ?_))⟩
  rw [atB]
  refine ⟨D,?_,?_,(Nat.le_mul_of_pos_left _ gp).trans_lt low,⟨h+u,h+j,hit.1⟩,⟨h+u,h+j,hit.2⟩⟩
  · exact (show 0<C by decide).trans_le (Nat.le_add_right ..)
  · change (217548082+4831838208*_)%9=1;omega
#print axioms tail
#print axioms paid
end CollatzConjecture.WalletRoundedRatioNative
