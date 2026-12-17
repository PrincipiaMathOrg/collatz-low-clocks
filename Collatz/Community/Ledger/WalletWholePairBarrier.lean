import Collatz.Community.Ledger.WalletWholePairBook
namespace CollatzConjecture.WalletWholePairBarrier
open WalletWholeH1 (b)
open WalletSixArmBarrier (floorRate Miss)
open WalletWholePairBook (Good arm base slope)
open private ratio lift from Collatz.Community.Ledger.WalletSixArmBarrier
set_option exponentiation.threshold 10000
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
theorem fixed (seed m H : ℕ) (odd : Odd m) :
    ∃ a r,r<2^H ∧ ∀ n,let q:=seed+2^2137*m*(r+2^H*n)
      Miss (b q) (arm a q) H :=by
  let c:=seed%512
  let k:=seed/512
  have digit : c<512:=Nat.mod_lt _ (by decide)
  have cut : c+512*k=seed:=Nat.mod_add_div .. 
  have choice : ∃ a,Good a c:=by
    rcases WalletWholePairBook.table ⟨c,digit⟩ with l|u
    · exact ⟨false,l⟩
    · exact ⟨true,u⟩
  obtain ⟨a,good⟩:=choice
  let z:=base a c+slope a c*k
  obtain ⟨v,vr,w,pre⟩:=WalletSuffixKernel.residue (z+1) 1 2128 (by decide)
  have begin_ : z+(1+v)=2^2128*w:=by have s:=pre 0;simp only [Nat.mul_zero,Nat.add_zero,Nat.one_mul] at s;omega
  obtain ⟨r,rb,u,tail⟩:=WalletSuffixKernel.residue w (slope a c*m) H ((WalletWholePairBook.odd a c).mul odd)
  refine ⟨a,r,rb,?_⟩
  intro n
  let p:=r+2^H*n
  let q:=seed+2^2137*m*p
  let j:=k+2^2128*m*p
  let y:=base a c+slope a c*j
  have hi : q=c+512*j:=by
    dsimp only [q,j]
    calc
      _ = (c+512*k)+2^2137*m*p :=by rw [cut]
      _ = _ :=by rw [show (2:ℕ)^2137=512*2^2128 by decide +kernel];ring
  have value : shortcutStep^[15] (arm a q)=y:=hi ▸ WalletWholePairBook.affine a c j
  have price : b q≤5*y:=hi ▸ WalletWholePairBook.ratio good j
  have lock : 2^H∣y+(1+v):=by
    refine ⟨2^2128*(u+slope a c*m*n),?_⟩
    have align : y+(1+v)=(z+(1+v))+2^2128*((slope a c*m)*p):=by dsimp [y,z,j];ring
    dsimp only [p] at align
    rw [align,begin_,←Nat.mul_add,tail n];ring
  have fee : 5*(1+v)≤floorRate:=(Nat.mul_le_mul_left 5 (by omega : 1+v≤2^2128)).trans (by decide +kernel : 5*2^2128≤floorRate)
  have after : Miss (b q) y H:=ratio (k:=1) (A:=5) (by omega : 0<1+v) (by decide) lock (by simpa using price) (by simpa using fee)
  have bp : 0<b q:=by dsimp [b];omega
  exact lift value (by cases a <;> dsimp [arm] <;> omega) (by decide) after
#print axioms fixed
end CollatzConjecture.WalletWholePairBarrier
