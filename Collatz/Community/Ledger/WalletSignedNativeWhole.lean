import Collatz.Community.Ledger.WalletSignedNativeTable
import Collatz.Community.Ledger.WalletSuffixKernel
namespace CollatzConjecture.WalletSignedNativeWhole
open WalletWholeCalledExit (Y B O common)
open WalletSignedNativeTable (Chart book)
open WalletSignedNativeKernel (f mu Fits)
local notation "T" =>shortcutStep
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
def N (c : Chart) (v : ℕ) := (Y v+c.z)/64-(-c.first).toNat
theorem cost {c : Chart} (bk : c∈book) (v : ℕ) : 0<N c v ∧ N c v≤2*B v :=by
  have ⟨zs,neg,low,_,_⟩:=WalletSignedNativeTable.chart bk
  unfold N Y B;omega

private theorem mask {L target x : ℕ} (lt : target<L) (eq : (L-target+x)%L=0) : x%L=target :=by
  have y : (L-target+x)%L=(L-target+target)%L :=by
    rw [eq,show L-target+target=L by omega,Nat.mod_self]
  have k : x%L=target%L:=Nat.ModEq.add_left_cancel' (L-target) y
  simpa only [Nat.mod_eq_of_lt lt] using k

theorem every {c : Chart} (bk : c∈book) (j b m : ℕ) (odd : Odd m) :
    ∃ d r : ℕ,d≤41 ∧ r<2^(6+j+d) ∧ ∀ k,
      let v:=b+m*(r+2^(6+j+d)*k)
      (Y v+c.z)%(2^(7+j))=2^(6+j) ∧ T^[d+j+6] (Y v)=T^[d+j] (N c v) :=by
  obtain ⟨r,d,small,fit⟩:=WalletSignedNativeTable.receipt bk j
  obtain ⟨zbound,neg,nonpos,first,phase⟩:=WalletSignedNativeTable.chart bk
  obtain ⟨rsmall,rodd,_⟩:=of_decide_eq_true fit
  let a:=2541865828329*m
  have oa : Odd a :=(show Odd (2541865828329:ℕ) by decide +kernel).mul odd
  obtain ⟨p,pb,w,front⟩:=WalletSuffixKernel.residue (Y b+c.z) a (6+j) oa
  let g:=mu j c.first
  have og : Odd g :=WalletSignedNativeKernel.odd j c.first
  obtain ⟨s,sb,u,tail⟩:=WalletSuffixKernel.residue (2^d-r+g*w) (g*a) d (og.mul oa)
  refine ⟨d,p+2^(6+j)*s,small,?_,?_⟩
  · rw [pow_add (2:ℕ) (6+j) d]
    calc
      _ < 2^(6+j)+2^(6+j)*s :=Nat.add_lt_add_right pb _
      _ = 2^(6+j)*(s+1) :=by ring
      _ ≤ _ :=Nat.mul_le_mul_left _ sb
  intro k
  let v:=b+m*(p+2^(6+j)*s+2^(6+j+d)*k)
  let i:=s+2^d*k
  let U:=w+a*i
  have raw:Y v+c.z=2^(6+j)*U :=by
    have l:Y v+c.z=Y b+c.z+a*(p+2^(6+j)*i) :=by
      unfold Y v a i;rw [pow_add (2:ℕ) (6+j) d];ring
    rw [l,front]
  have endmod:(g*U)%(2^d)=r :=by
    apply mask rsmall
    have t:2^d-r+g*U=2^d*(u+g*a*k) :=by rw [←tail k];unfold U i;ring
    rw [t,Nat.mul_mod_right]
  have dp:0<d :=by
    by_contra! h
    have zd:d=0 :=by omega
    rw [zd] at rsmall
    norm_num at rsmall
    omega
  have ob:U%2=1 :=by
    have dv:2∣2^d :=by exact pow_dvd_pow 2 dp
    have e:Nat.ModEq (2^d) (g*U) r :=by change (g*U)%_=r%_;rw [endmod,Nat.mod_eq_of_lt rsmall]
    have eq:(g*U)%2=r%2 :=e.of_dvd dv
    obtain ⟨q,qq⟩:=og
    rw [Nat.mul_mod,show g%2=1 by omega,Nat.one_mul,Nat.mod_mod] at eq
    exact eq.trans rodd
  have dy:(Y v+c.z)%(2^(7+j))=2^(6+j) :=by
    rw [raw,show 7+j=6+j+1 by omega,pow_succ,Nat.mul_mod_mul_left,ob,Nat.mul_one]
  have ci:(Y v:ℤ)+(c.z:ℤ)=2^(6+j)*(U:ℤ) :=by exact_mod_cast raw
  have castY:(Y v:ℤ)=-(c.z:ℤ)+2^(6+j)*(U:ℤ) :=by omega
  have rc:(N c v:ℤ)=f^[6] (-(c.z:ℤ))+2^j*(U:ℤ) :=by
    rw [first]
    have ncost:0<N c v :=(cost bk v).1
    have div:(Y v+c.z)/64=2^j*U :=by rw [raw,pow_add (2:ℕ) 6 j];simp [Nat.mul_assoc]
    unfold N at ncost ⊢
    rw [div] at ncost ⊢
    have zz:(0:ℤ)≤ -c.first :=by omega
    have zz':(((-c.first).toNat:ℕ):ℤ) = -c.first :=Int.toNat_of_nonneg zz
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_pow,zz'];push_cast;ring
  refine ⟨dy,?_⟩
  have p:=WalletSignedNativeKernel.purchase castY rc (r:=r) (d:=d)
  rw [first,phase] at p
  exact p fit endmod
#print axioms every
end CollatzConjecture.WalletSignedNativeWhole
