import Collatz.Community.Ledger.WalletSisterEnd
import Collatz.Community.Ledger.WalletSuffixKernel
namespace CollatzConjecture.WalletSisterOriginalRay
open WalletWholeCalledExit (Y O B)
open WalletCalledSisterCore (D F L M Z)
open WalletSisterEnd (d a paired bounds)
open Row314CommonRank (parent Paid)
open Row314FootRank (Foot)
local notation "T" => shortcutStep
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
abbrev J (t : ℕ) :=18+6*t
abbrev V (t r k : ℕ) :=3^30*(r+2^(J t+d t)*k)

private theorem mask {L target x : ℕ} (lt : target<L) (eq : (L-target+x)%L=0) : x%L=target :=by
  have y : (L-target+x)%L=(L-target+target)%L :=by
    rw [eq,show L-target+target=L by omega,Nat.mod_self]
  have k : x%L=target%L:=Nat.ModEq.add_left_cancel' (L-target) y
  simpa only [Nat.mod_eq_of_lt lt] using k

theorem place (t : ℕ) : ∃ r<2^(J t+d t),∀ k,∃ u,
    Y (V t r k)+112=3*2^(J t)*u ∧ (27^t*u)%(2^(d t))=a t :=by
  let q:ℕ:=3^55
  have odd : Odd q :=(show Odd (3:ℕ) by decide).pow
  obtain ⟨r,rb,w,first⟩:=WalletSuffixKernel.residue 805510056151 q (J t) odd
  have os : Odd (27^t*q) :=((show Odd (27:ℕ) by decide).pow).mul odd
  obtain ⟨s,sb,u,more⟩:=WalletSuffixKernel.residue (2^(d t)-a t+27^t*w) (27^t*q) (d t) os
  refine ⟨r+2^(J t)*s,?_,?_⟩
  · rw [pow_add (2:ℕ) (J t) (d t)]
    calc
      _ < 2^(J t)+2^(J t)*s :=Nat.add_lt_add_right rb _
      _ = 2^(J t)*(s+1) :=by ring
      _ ≤ _ :=Nat.mul_le_mul_left _ sb
  intro n
  let i:=s+2^(d t)*n
  refine ⟨w+q*i,?_,?_⟩
  · have dyn : Y (V t (r+2^(J t)*s) n)+112=3*(805510056151+q*(r+2^(J t)*i)) :=by
      unfold Y V
      rw [pow_add (2:ℕ) (J t) (d t)]
      dsimp [q,i];ring
    rw [dyn,first i];ring
  · apply mask (bounds t).2.2
    have eq : 2^(d t)-a t+27^t*(w+q*i)=2^(d t)*(u+27^t*q*n) :=by
      rw [←more n];dsimp [i];ring
    rw [eq,Nat.mul_mod_right]

theorem genuine {v t u : ℕ} (lift : Y v+112=3*2^(J t)*u) : Foot (F v) :=by
  apply WalletCalledSisterCore.foot
  have z : 2^(J t)=262144*2^(6*t) :=by unfold J;rw [pow_add];rfl
  unfold Y at lift
  rw [z] at lift
  have rr:2416530168341+2541865828329*v+112=786432*(2^(6*t)*u) :=by rw [lift];ring
  omega

theorem book (t : ℕ) : ∃ r<2^(J t+d t),∀ k,let v:=V t r k
    Foot (F v) ∧ T^[d t+J t] (L v)=T^[d t+J t] (M v) ∧
    T^[7+J t] (Y v)=T^[7+J t] (Z v) ∧ ∀ i≤6+J t,T^[i] (Y v)≠T^[i] (Z v) :=by
  obtain ⟨r,rb,win⟩:=place t
  refine ⟨r,rb,?_⟩
  intro k
  dsimp only
  obtain ⟨u,head,cell⟩:=win k
  exact ⟨genuine head,paired _ _ _ head cell⟩

theorem priced {tariff : ℕ→ℕ} (t : ℕ)
    (fund : ∀ v,Foot (F v) → tariff (D v)<tariff (O v)) :
    ∃ r<2^(J t+d t),∀ k h,parent h=O (V t r k) → Paid tariff h :=by
  obtain ⟨r,rb,win⟩:=book t
  refine ⟨r,rb,?_⟩
  intro k h shape
  have ⟨foot,lo,hi,_⟩:=win k
  exact WalletCalledSisterCore.buy shape (fund _ foot) ⟨_,_,lo⟩ ⟨_,_,hi⟩

#print axioms place
#print axioms book
#print axioms priced
end CollatzConjecture.WalletSisterOriginalRay
