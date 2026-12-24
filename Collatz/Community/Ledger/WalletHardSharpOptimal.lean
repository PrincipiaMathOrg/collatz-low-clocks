import Collatz.Community.Ledger.Lower16DutyPlacement
import Collatz.Community.Ledger.WalletHardSharpUpper
import Collatz.Community.Ledger.WalletHardSharpLower
import Collatz.Community.Ledger.WalletUpperSharpOptimal
namespace CollatzConjecture.WalletHardSharpOptimal
open WalletHardSharpSpine (Head R C P delta)
open Lower16DutyEndpoints (b)
open WalletUpperSharpOptimal (Pass)
open WalletSuffixKernel (M)
set_option exponentiation.threshold 16000
set_option maxHeartbeats 4200000
set_option maxRecDepth 20000
def Eventual (h d seed m : ℕ) := ∃ r<2^(d-h),∃ N H,∀ n,N≤n →
    Pass (b (seed+2^h*m*(r+2^(d-h)*n))) H
theorem optimal {h d seed w m : ℕ} (head : Head h seed w) (deep : R≤h) (hd : h≤d) (odd : Odd m) :
    Eventual h d seed m ↔ P*M*3^h<C*2^d :=by
  have mp:=Odd.pos odd
  let A:=d-h
  have ed : d=h+A :=by dsimp [A];omega
  have mul : 2^d=2^h*2^A :=by rw [ed,pow_add]
  constructor
  · rintro ⟨r,_,N,H,all⟩
    by_contra! blocked
    let q0:=seed+2^h*m*r
    have h0 : Head h q0 (w+3^44*m*r) :=by
      unfold Head at head ⊢;dsimp [q0];rw [WalletHardSharpSpine.affine,head];ring
    obtain ⟨z,_,fail⟩:=WalletHardSharpLower.escape h0 ((by decide : 2≤R).trans deep) hd blocked m odd H
    let n:=z+2^H*N
    have huge : N≤n :=by dsimp [n];have le:=Nat.le_mul_of_pos_left N (Nat.two_pow_pos H);omega
    obtain ⟨i,_,j,lim,⟨_,_⟩,⟨_,yes⟩⟩:=all n huge
    have bad:=fail N j lim
    have eq : q0+2^d*m*(z+2^H*N)=seed+2^h*m*(r+2^A*n) :=by dsimp [q0,n];rw [mul];ring
    rw [eq] at bad
    exact (not_lt_of_ge bad) yes
  intro good
  obtain ⟨r,rb,digits⟩:=WalletHardSharpUpper.choose head m odd A
  refine ⟨r,rb,delta*M*3^h+1,R+d+100,?_⟩
  intro n lim
  let q:=seed+2^h*m*(r+2^A*n)
  obtain ⟨x,v,shape,word⟩:=digits n
  have powp:=Nat.mul_pos (Nat.two_pow_pos h) mp
  have nq : n≤q :=by
    have p:=Nat.le_mul_of_pos_left n (Nat.two_pow_pos A)
    have u:=Nat.le_mul_of_pos_left (r+2^A*n) powp
    dsimp [q];omega
  have bq : q≤b q :=(WalletHardSharpSpine.large q).2.1
  have large : delta*M*3^h<b q :=(Nat.lt_of_succ_le lim).trans_le (nq.trans bq)
  have vf:=WalletHardSharpUpper.price shape word (ed ▸ good) large
  obtain ⟨lp,fit⟩:=WalletHardSharpSpine.lower_fit deep shape
  obtain ⟨endval,vp⟩:=WalletHardSharpUpper.cap deep shape word
  rw [←ed] at endval
  exact ⟨R+50,by omega,d+50,by omega,⟨lp,fit⟩,endval ▸ vp,endval ▸ vf⟩
theorem starts (h seed m : ℕ) (odd : Odd m) :
    ∃ r<2^h,∀ n,∃ w,Head h (seed+m*(r+2^h*n)) w :=by
  have slope : Odd (3^44*m) :=(show Odd (3^44:ℕ) by decide +kernel).mul odd
  obtain ⟨r,rb,u,all⟩:=WalletSuffixKernel.residue (WalletHardSharpSpine.a seed) (3^44*m) h slope
  refine ⟨r,rb,fun n=>⟨u+(3^44*m)*n,?_⟩⟩
  unfold Head
  rw [WalletHardSharpSpine.affine,←all n];ring
theorem scarce (h : ℕ) : ∃ r<2^h,∀ n,∃ w,
    Head h (6021004+129140163*(r+2^h*n)) w ∧
    Lower16DutyEndpoints.z (6021004+129140163*(r+2^h*n))%129140163=76024744 :=by
  obtain ⟨r,rb,all⟩:=starts h 6021004 129140163 (by decide +kernel)
  refine ⟨r,rb,?_⟩
  intro n;obtain ⟨w,shape⟩:=all n
  exact ⟨w,shape,Lower16DutyPlacement.scarce _⟩
#print axioms starts
#print axioms scarce
#print axioms optimal
end CollatzConjecture.WalletHardSharpOptimal
