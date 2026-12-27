import Collatz.Community.Ledger.WalletUpperSharpExact
namespace CollatzConjecture.WalletUpperSharpOptimal
open WalletUpperSharpSpine (Head R)
open WalletSuffixLower (b)
open WalletSuffixKernel (M)
set_option exponentiation.threshold 16000
set_option maxHeartbeats 4200000
set_option maxRecDepth 20000
def Pass (B H : ℕ) := ∃ i≤H,∃ j≤H,
    (0<shortcutStep^[i] B ∧ M*shortcutStep^[i] B<B) ∧
    (0<shortcutStep^[j] (9*B-1) ∧ M*shortcutStep^[j] (9*B-1)<B)
def Eventual (h d seed m : ℕ) := ∃ r<2^(d-h),∃ N H,∀ n,N≤n →
    Pass (b (seed+2^h*m*(r+2^(d-h)*n))) H
theorem optimal {h d seed w m : ℕ} (head : Head h seed w) (deep : R≤h) (hd : h≤d) (odd : Odd m) :
    Eventual h d seed m ↔ 6561*M*3^h<576*2^d :=by
  have mp:=Odd.pos odd
  let A:=d-h
  have ed : d=h+A :=by dsimp [A];omega
  have mul : 2^d=2^h*2^A :=by rw [ed,pow_add]
  constructor
  · rintro ⟨r,_,N,H,all⟩
    by_contra! blocked
    let q0:=seed+2^h*m*r
    have h0 : Head h q0 (w+729*m*r) :=by
      unfold Head at head ⊢;dsimp [q0];rw [Nat.mul_add,←Nat.add_assoc,head];ring
    obtain ⟨z,_,fail⟩:=WalletUpperSharpLower.escape h0 hd blocked m odd H
    let n:=z+2^H*N
    have huge : N≤n :=by dsimp [n];have le:=Nat.le_mul_of_pos_left N (Nat.two_pow_pos H);omega
    obtain ⟨i,_,j,lim,⟨_,_⟩,⟨_,yes⟩⟩:=all n huge
    have bad:=fail N j lim
    have eq : q0+2^d*m*(z+2^H*N)=seed+2^h*m*(r+2^A*n) :=by dsimp [q0,n];rw [mul];ring
    rw [eq] at bad
    exact (not_lt_of_ge bad) yes
  intro good
  obtain ⟨r,rb,digits⟩:=WalletUpperSharpPrice.choose head m odd A
  refine ⟨r,rb,1134*M*3^h+1,R+d+12,?_⟩
  intro n lim
  let q:=seed+2^h*m*(r+2^A*n)
  obtain ⟨x,v,shape,word⟩:=digits n
  have xPos : 0<x :=by by_contra! z;unfold Head at shape;rw [show x=0 by omega,Nat.mul_zero] at shape;omega
  have powp:=Nat.mul_pos (Nat.two_pow_pos h) mp
  have nq : n≤q :=by
    have p:=Nat.le_mul_of_pos_left n (Nat.two_pow_pos A)
    have u:=Nat.le_mul_of_pos_left (r+2^A*n) powp
    dsimp [q];omega
  have bq : q≤b q :=by unfold b;omega
  have large : 1134*M*3^h<b q :=(Nat.lt_of_succ_le lim).trans_le (nq.trans bq)
  have vf:=WalletUpperSharpExact.price shape word (ed ▸ good) large
  obtain ⟨lp,fit⟩:=WalletUpperSharpSpine.lower_fit deep shape
  have vp : 0<v :=by
    have xp : 0<3^h*x :=Nat.mul_pos (by positivity) xPos
    rw [Nat.mul_assoc] at word;by_contra! z;rw [show v=0 by omega,Nat.mul_zero] at word;omega
  have endval : shortcutStep^[d+6] (9*b q-1)=v :=by
    rw [show d+6=A+(h+6) by omega,Function.iterate_add_apply,WalletUpperSharpSpine.upper_form shape,
      word,show 1+2^A*v-1=2^A*v by omega,Lower16DoublePurchase.halves]
  exact ⟨R+6,by omega,d+6,by omega,⟨lp,fit⟩,endval ▸ vp,endval ▸ vf⟩
#print axioms optimal
end CollatzConjecture.WalletUpperSharpOptimal
